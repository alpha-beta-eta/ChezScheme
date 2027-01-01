;;; random.ms
;;; 
;;; Licensed under the Apache License, Version 2.0 (the "License");
;;; you may not use this file except in compliance with the License.
;;; You may obtain a copy of the License at
;;; 
;;; http://www.apache.org/licenses/LICENSE-2.0
;;; 
;;; Unless required by applicable law or agreed to in writing, software
;;; distributed under the License is distributed on an "AS IS" BASIS,
;;; WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
;;; See the License for the specific language governing permissions and
;;; limitations under the License.

;;; Randomized tests that compare different ways of computing the same
;;; result:
;;;
;;;   random-programs     interpreted vs. compiled whole programs
;;;   random-arithmetic   interpreted vs. compiled expressions on fixnums,
;;;                       flonums, and mutable objects
;;;   random-primitives   procedure vs. inlined forms of primitives
;;;   random-ftype        fields at random offsets vs. bytevector operations
;;;   random-foreign      foreign-procedure vs. foreign-callable vs. C
;;;
;;; The seeds and the number of cases are fixed, so a run is repeatable
;;; and short.  To search for new problems, set these environment variables:
;;;
;;;   RANDOM_MATS_SCALE   multiplies the number of cases (default 1)
;;;   RANDOM_MATS_SEED    the seed of the first case (default 1); each
;;;                       later case uses the next seed
;;;
;;; For example, in the "mats" build directory:
;;;
;;;   RANDOM_MATS_SEED=5000 RANDOM_MATS_SCALE=20 zuo . random.mo
;;;
;;; A failure message contains the seed of the case, and setting
;;; RANDOM_MATS_SEED to that seed makes the case the first one to run in the
;;; same configuration.  The case can differ in another configuration,
;;; because the generators do not control the order in which arguments are
;;; evaluated.  The message therefore also contains the generated
;;; expression.
;;;
;;; The generators set the compiler parameters that they depend on, so the
;;; expressions are compiled the same way in all mats configurations.

(define random-mat-parameter
  (lambda (name default)
    (let ([s (getenv name)])
      (or (and s (string->number s)) default))))

;; evaluates one of the expressions, chosen at random according to the weights
(define-syntax choose
  (syntax-rules ()
    [(_ [w e1 e2 ...] ...)
     (let loop ([n (random (+ w ...))]
                [choices (list (cons w (lambda () e1 e2 ...)) ...)])
       (if (< n (caar choices))
           ((cdar choices))
           (loop (- n (caar choices)) (cdr choices))))]))

(define pick (lambda (ls) (list-ref ls (random (length ls)))))

;; evaluates the expression n times
(define-syntax repeat
  (syntax-rules ()
    [(_ n e) (map (lambda (i) e) (iota n))]))

(define random-between ; inclusive
  (lambda (lo hi)
    (+ lo (random (+ (- hi lo) 1)))))

;; returns the value of the expression or (exception "message")
(define-syntax value-or-exception
  (syntax-rules ()
    [(_ e)
     (call/cc
       (lambda (k)
         (with-exception-handler
           (lambda (c)
             (unless (warning? c)
               (k (list 'exception
                        (with-output-to-string (lambda () (display-condition c)))))))
           (lambda () e))))]))

(define exception-result?
  (lambda (x)
    (and (pair? x) (eq? (car x) 'exception))))

(define with-random-seed
  (lambda (seed thunk)
    ; spread out the seeds, since consecutive ones produce similar sequences
    (parameterize ([random-seed (+ 1 (modulo (* seed 2654435761) (- (expt 2 32) 1)))])
      (thunk))))

;; formats the description first, since printing a condition abbreviates its
;; irritants
(define random-case-failure
  (lambda (who seed failure)
    (errorf who "failure with RANDOM_MATS_SEED=~a: ~a" seed (format "~s" failure))))

;; calls `run-case` for each seed; it returns #f or a description of a failure
(define run-random-cases
  (lambda (who count run-case)
    (let ([first-seed (random-mat-parameter "RANDOM_MATS_SEED" 1)]
          [count (* count (random-mat-parameter "RANDOM_MATS_SCALE" 1))])
      (do ([i 0 (+ i 1)])
          ((>= i count) #t)
        (let* ([seed (+ first-seed i)]
               [failure (with-random-seed seed run-case)])
          (when failure
            (random-case-failure who seed failure)))))))

;; compiles with or without the source optimizer, independent of the
;; configuration of the mats
(define compile-with
  (lambda (level optimize? e)
    (parameterize ([optimize-level level]
                   [run-cp0 (if optimize? (lambda (cp0 x) (cp0 x)) (lambda (cp0 x) x))]
                   [enable-type-recovery optimize?]
                   [generate-inspector-information #f])
      (compile e))))

;; the reference result is always computed by safe code
(define interpret-safe
  (lambda (e)
    (parameterize ([optimize-level 2]
                   [run-cp0 (lambda (cp0 x) (cp0 x))])
      (interpret e))))

(define random-fixnum
  (lambda ()
    (choose
      [1 (pick (list 0 1 -1 2 7 (greatest-fixnum) (least-fixnum)
                     (- (greatest-fixnum) 1) (+ (least-fixnum) 1)))]
      [1 (random-between -100 100)]
      [1 (* (pick '(1 -1))
            (min (greatest-fixnum)
                 (+ (expt 2 (random (fixnum-width))) (random-between -1 1))))]
      [1 (random-between (least-fixnum) (greatest-fixnum))])))

(define random-flonum
  (lambda ()
    (choose
      [1 (pick '(0.0 -0.0 1.0 -1.0 +inf.0 -inf.0 +nan.0 1.5 2.5 -0.5 1e-320 1e300 9007199254740993.0))]
      [1 (- (random 100.0) 50.0)]
      [1 (fixnum->flonum (random-between -10 10))])))

;;; ------------------------------------------------------------------------
;;; Whole programs: nested procedures, loops, multiple values, continuations,
;;; continuation attachments, assignments, and unboxed flonums

(define random-program-values ; has a multiple-value tail call
  (lambda x*
    (let ([n (length (#%$current-attachments))])
      (apply values (map (lambda (x) (fx+/wraparound x n)) x*)))))
(define random-program-call (lambda (p) (p)))
(define random-program-list (list 1 2 3))

(module (random-program-case)
  ;; An environment is a list of (name . kind), where kind is `int`, `fl`, or
  ;; (fn <number of arguments>).  In addition, `st` lists the variables that
  ;; can be assigned (and continuations that can be called, as lists), and
  ;; `d` is the remaining depth.
  (define counter 0)
  (define (fresh prefix)
    (set! counter (+ counter 1))
    (string->symbol (format "~a~a" prefix counter)))
  (define (bind kind x* env)
    (append (map (lambda (x) (cons x kind)) x*) env))
  (define (names kind env)
    (map car (filter (lambda (b) (eq? (cdr b) kind)) env)))

  ;; fixnum expressions
  (define (int d env st)
    (define (arg) (int (- d 1) env '()))
    (define (sub d env) (int d env '()))
    (if (<= d 0)
        (choose
          [1 '(length (#%$current-attachments))]
          [7 (let ([x* (names 'int env)])
               (if (and (pair? x*) (< (random 4) 3))
                   (pick x*)
                   (random-between -10 9)))])
        (let ([d (- d 1)])
          (choose
            [1 (list (pick '(fx+/wraparound fx-/wraparound fxlogxor fxmin)) (arg) (arg))]
            [1 `(if ,(test d env) ,(int d env st) ,(int d env st))]
            [1 `(if (fl< ,(fl d env) ,(fl d env)) ,(int d env st) ,(int d env st))]
            [2 (let ([x* (repeat (random-between 1 4) (fresh 'x))])
                 `(let ,(map (lambda (x) (list x (arg))) x*)
                    ,(int d (bind 'int x* env) (append x* st))))]
            [1 (let ([x (fresh 'f)])
                 `(let ([,x ,(fl d env)]) ,(int d (bind 'fl (list x) env) st)))]
            [2 (let ([n (random 7)] [f (fresh 'f)])
                 `(let ([,f ,(proc n d env)])
                    ,(int d (bind (list 'fn n) (list f) env) st)))]
            [2 (let ([f* (filter (lambda (b) (pair? (cdr b))) env)])
                 (if (null? f*)
                     (arg)
                     (let ([f (pick f*)])
                       `(,(car f) ,@(repeat (cadr (cdr f)) (sub (- d 1) env))))))]
            [2 (loop d env)]
            [2 (receive-values d env)]
            [2 (if (null? st)
                   (arg)
                   (let ([x (pick st)])
                     (if (pair? x)
                         `(,(car x) ,(arg))
                         `(begin (set! ,x ,(arg)) ,(int d env st)))))]
            [1 `(#%$call-setting-continuation-attachment ,(arg) (lambda () ,(sub d env)))]
            [1 (let ([x (fresh 'k)])
                 `(,(pick '(#%$call-getting-continuation-attachment
                            #%$call-consuming-continuation-attachment))
                   ,(arg)
                   (lambda (,x) ,(sub d (bind 'int (list x) env)))))]
            [1 (let ([k (fresh 'k)])
                 `(call/cc (lambda (,k) ,(int d env (list (list k))))))]
            [1 (mutual-recursion d env)]
            [1 (let* ([x* (repeat 3 (fresh 'p))]
                      [n (random 4)] ; required arguments, or 3 and no rest argument
                      [rest (fresh 'r)]
                      [x* (list-head x* n)])
                 `(apply
                    (lambda (,@x* . ,(if (= n 3) '() rest))
                      ,(let ([body (sub d (bind 'int x* env))])
                         (if (= n 3) body `(fx+/wraparound (length ,rest) ,body))))
                    (map (lambda (q) (fx* q ,(random 9))) random-program-list)))]))))

  (define (proc n d env)
    (let ([x* (repeat n (fresh 'p))])
      `(lambda ,x* ,(int d (bind 'int x* env) x*))))

  (define (loop d env)
    (let* ([f (fresh 'loop)] [i (fresh 'i)]
           [x* (repeat (random-between 1 6) (fresh 'a))]
           [init* (map (lambda (x) (int d env '())) x*)]
           [env (bind 'int (cons i x*) env)])
      (define (sub) (int (- d 1) env '()))
      (define (again) `(,f (fx- ,i 1) ,@(map (lambda (x) (sub)) x*)))
      `(let ,f ([,i ,(random 4)] ,@(map list x* init*))
         (if (fx<= ,i 0)
             ,(sub)
             ,(choose
                [2 (again)]
                [1 `(if ,(test (- d 1) env) ,(again) ,(sub))]
                [1 `(fxlogxor ,(again) ,(sub))])))))

  (define (mutual-recursion d env)
    (let* ([f (fresh 'ev)] [g (fresh 'od)]
           [n (fresh 'n)] [a (fresh 'a)] [m (fresh 'n)] [b (fresh 'b)]
           [f-env (bind 'int (list a n) env)]
           [g-env (bind 'int (list b m) env)])
      (define (sub env) (int (- d 1) env '()))
      `(letrec ([,f (lambda (,n ,a)
                      (if (fx<= ,n 0) ,(sub f-env) (,g (fx- ,n 1) ,(sub f-env))))]
                [,g (lambda (,m ,b)
                      (if (fx<= ,m 0)
                          ,(sub g-env)
                          ,(choose
                             [1 `(,f (fx- ,m 1) ,b)]
                             [1 `(fx+/wraparound 1 (,f (fx- ,m 1) ,(sub g-env)))])))])
         (,(pick (list f g)) ,(random 4) ,(int d env '())))))

  (define (receive-values d env)
    (let* ([n (random 6)] [rest? (= 0 (random 4))]
           [x* (repeat n (fresh 'm))] [r (fresh 'r)]
           [body (int d (bind 'int x* env) '())]
           [clause (if rest?
                       `((,@x* . ,r) (fx+/wraparound (length ,r) ,body))
                       `(,x* ,body))]
           [producer `(lambda () ,(vals (+ n (if rest? (random 4) 0)) d env))])
      `(call-with-values
         ,producer
         ,(choose
            [1 (let ([y (fresh 'y)])
                 `(case-lambda
                    ,clause
                    ,@(if (and rest? (= n 0)) '() `([(,y . ,(fresh 'z)) ,y]))))]
            [2 `(lambda ,@clause)]))))

  ;; expressions that return k fixnums
  (define (vals k d env)
    (if (<= d 0)
        `(values ,@(repeat k (int 0 env '())))
        (let ([d (- d 1)])
          (choose
            [1 `(values ,@(repeat k (int d env '())))]
            [1 `(if ,(test d env) ,(vals k d env) ,(vals k d env))]
            [1 (let ([x (fresh 'x)])
                 `(let ([,x ,(int d env '())]) ,(vals k d (bind 'int (list x) env))))]
            [1 (let ([x* (repeat (random 5) (fresh 'w))])
                 `(call-with-values
                    (lambda () ,(vals (length x*) d env))
                    (lambda ,x* ,(vals k d (bind 'int x* env)))))]
            [1 `(random-program-call (lambda () ,(vals k d env)))]
            [1 `(call-with-values (lambda () ,(vals k d env)) random-program-values)]
            [2 `(#%$call-setting-continuation-attachment
                 ,(int d env '())
                 (lambda () ,(vals k d env)))]
            [1 (let ([x (fresh 'k)])
                 `(,(pick '(#%$call-getting-continuation-attachment
                            #%$call-consuming-continuation-attachment))
                   ,(int d env '())
                   (lambda (,x) ,(vals k d (bind 'int (list x) env)))))]))))

  ;; flonum expressions
  (define (fl d env)
    (if (<= d 0)
        (let ([x* (names 'fl env)])
          (if (and (pair? x*) (< (random 3) 2))
              (pick x*)
              (pick '(1.5 -2.0 0.25 3.0))))
        (let ([d (- d 1)])
          (choose
            [3 (list (pick '(fl+ fl- fl*)) (fl d env) (fl d env))]
            [1 `(if ,(test d env) ,(fl d env) ,(fl d env))]
            [1 `(fixnum->flonum (fxlogand 255 ,(int d env '())))]
            [1 (let* ([f (fresh 'fl)] [i (fresh 'i)] [a (fresh 'fa)] [b (fresh 'fb)]
                      [loop-env (bind 'int (list i) (bind 'fl (list a b) env))])
                 (define (sub) (fl (- d 1) loop-env))
                 `(let ,f ([,i ,(random 4)] [,a ,(fl d env)] [,b ,(fl d env)])
                    (if (fx<= ,i 0) ,(sub) (,f (fx- ,i 1) ,(sub) ,(sub)))))]
            [1 (let ([x (fresh 'f)])
                 `(let ([,x ,(fl d env)]) ,(fl d (bind 'fl (list x) env))))]))))

  (define (test d env)
    (if (<= d 0)
        `(fx< ,(int 0 env '()) ,(int 0 env '()))
        (let ([d (- d 1)])
          (choose
            [1 `(not ,(test d env))]
            [1 `(and ,(test d env) ,(test d env))]
            [1 `(or ,(test d env) ,(test d env))]
            [1 `(fl< ,(fl d env) ,(fl d env))]
            [1 `(fx< ,(int d env '()) ,(int d env '()))]))))

  (define (size e)
    (if (pair? e) (+ (size (car e)) (size (cdr e))) 1))

  (define (run evaluate e)
    (value-or-exception ((evaluate e) 3 -4)))

  (define configurations
    (list
      (cons 'safe (lambda (e) (compile-with 2 #t e)))
      (cons 'safe-unoptimized (lambda (e) (compile-with 2 #f e)))
      (cons 'unsafe (lambda (e) (compile-with 3 #t e)))
      (cons 'unsafe-unoptimized (lambda (e) (compile-with 3 #f e)))
      (cons 'no-lifting
        (lambda (e)
          (parameterize ([enable-unsafe-application #t] [#%$lift-closures #f])
            (compile-with 3 #f e))))
      (cons 'no-closure-optimization
        (lambda (e)
          (parameterize ([#%$optimize-closures #f] [generate-interrupt-trap #f])
            (compile-with 2 #f e))))
      (cons 'profile
        (lambda (e)
          (parameterize ([compile-profile 'source] [debug-level 3])
            (compile-with 2 #f e))))))

  ;; returns #f or (expected (configuration got) ...); programs that do not
  ;; return a fixnum are ignored, which can happen while shrinking
  (define (mismatch e)
    (let ([expected (run interpret-safe e)])
      (and (fixnum? expected)
           (let ([got* (filter (lambda (got) (not (equal? (cadr got) expected)))
                               (map (lambda (c) (list (car c) (run (cdr c) e)))
                                    configurations))])
             (and (pair? got*) (cons expected got*))))))

  ;; repeatedly replaces an expression with a constant or a subexpression, or
  ;; drops a subexpression, as long as there is still a mismatch
  (define (shrink e)
    (define budget 2000)
    (define (still-fails? e)
      (and (> budget 0)
           (begin (set! budget (- budget 1)) (mismatch e))
           e))
    (define (step x rebuild)
      (and (pair? x)
           (or (ormap (lambda (y)
                        (and (< (size y) (size x)) (still-fails? (rebuild y))))
                      (cons 1 (if (list? x) (filter pair? x) '())))
               (let loop ([before '()] [x x])
                 (and (pair? x)
                      (let ([rebuild-rest (lambda (rest) (rebuild (append (reverse before) rest)))])
                        (or (and (pair? before) (pair? (car x))
                                 (still-fails? (rebuild-rest (cdr x))))
                            (step (car x) (lambda (y) (rebuild-rest (cons y (cdr x)))))
                            (loop (cons (car x) before) (cdr x)))))))))
    (let loop ([e e])
      (let ([smaller (step (caddr e) (lambda (body) (list (car e) (cadr e) body)))])
        (if smaller (loop smaller) e))))

  (define (random-program-case)
    (set! counter 0)
    (let* ([env '((g1 . int) (g2 . int))]
           [e (let loop ()
                (let ([e (int (random-between 3 7) env '())])
                  (if (< 10 (size e) 1500) e (loop))))]
           [e `(lambda (g1 g2) ,e)])
      (and (mismatch e)
           (let ([e (shrink e)])
             (list 'expected-and-got (mismatch e) 'program e))))))

(mat random-programs
  (run-random-cases 'random-programs 400 random-program-case)
)

;;; ------------------------------------------------------------------------
;;; Expressions that stress the back end: conditional selection, division by
;;; constants, memory operations of various widths, and compare-and-set

(module (random-arithmetic-case)
  (define counter 0)
  (define (fresh)
    (set! counter (+ counter 1))
    (string->symbol (format "t~a" counter)))
  (define fx-vars (make-parameter '()))
  (define fl-vars (make-parameter '()))

  (define (shift-amount) (random (fixnum-width)))
  (define (endianness) `(quote ,(pick '(big little))))
  (define (index n size d) ; multiple of size less than n, where n/size is a power of 2
    (choose
      [1 (* size (random (quotient n size)))]
      [1 `(fxlogand ,(fx d) ,(- n size))]))
  ; 32-bit values are not always fixnums
  (define wide? (> (fixnum-width) 33))

  (define (constant)
    (choose
      [1 (random-fixnum)]
      [1 (pick '(#t #f () #\a #\b #\nul))]
      [1 (expt 2 (random (- (fixnum-width) 1)))]
      [1 (random-between -150 150)]
      [1 (integer->char (random 5000))]))

  (define (divisor)
    (let ([n (choose
               [1 (* (pick '(1 -1)) (expt 2 (random (- (fixnum-width) 1))))]
               [1 (random-between -20 20)]
               [1 (random-fixnum)])])
      (if (eqv? n 0) 3 n)))

  (define (fx d)
    (if (<= d 0)
        (choose [3 (pick (fx-vars))] [1 (random-fixnum)])
        (let ([d (- d 1)])
          (choose
            [1 `(if ,(test d) ,(fx d) ,(fx d))]
            [1 `(if ,(test d) ,(random-fixnum) ,(random-fixnum))]
            ; constants that differ by a power of 2
            [1 (let* ([a (random-fixnum)]
                      [b (+ a (* (pick '(1 -1)) (expt 2 (random (- (fixnum-width) 2)))))])
                 `(if ,(test d) ,a ,(if (fixnum? b) b a)))]
            [1 (list (pick '(fx+/wraparound fx-/wraparound fx*/wraparound)) (fx d) (fx d))]
            [1 (list (pick '(fxlogand fxlogor fxlogxor fxmin fxmax)) (fx d) (fx d))]
            [1 `(fxpopcount (fxlogand ,(fx d) (greatest-fixnum)))]
            [1 (list (pick '(fxsll/wraparound fxsra fxsrl))
                     (fx d)
                     (choose [1 (shift-amount)] [1 `(fxlogand ,(fx d) 15)]))]
            [1 (list (pick '(fxquotient fxremainder fxmodulo fxdiv fxmod fxdiv0 fxmod0
                             quotient remainder modulo div mod div0 mod0))
                     (fx d)
                     (divisor))]
            [1 `(fxvector-ref fxv (fxlogand ,(fx d) 7))]
            [1 (choose
                 [1 `(,(pick '(bytevector-s16-ref bytevector-u16-ref)) bv ,(index 32 2 d) ,(endianness))]
                 [(if wide? 1 0)
                  `(,(pick '(bytevector-s32-ref bytevector-u32-ref)) bv ,(index 32 4 d) ,(endianness))])]
            [1 `(,(pick '(bytevector-u8-ref bytevector-s8-ref)) bv ,(index 32 1 d))]
            [1 (let ([t (fresh)])
                 `(let ([,t ,(fx d)])
                    ,(parameterize ([fx-vars (cons t (fx-vars))]) (fx d))))]))))

  (define (test d)
    (choose
      [2 (list (pick '(fx< fx<= fx= fx> fx>=)) (fx d) (fx d))]
      [2 (list (pick '(fl< fl<= fl= fl> fl>=)) (fl d) (fl d))]
      [1 `(fxlogtest ,(fx d) ,(fx d))]))

  (define (fl d)
    (if (<= d 0)
        (choose [3 (pick (fl-vars))] [1 (random-flonum)])
        (let ([d (- d 1)])
          (choose
            [2 `(if ,(test d) ,(fl d) ,(fl d))]
            [1 (let ([a (pick (fl-vars))] [b (pick (fl-vars))])
                 `(if (,(pick '(fl< fl> fl<=)) ,a ,b) ,@(pick (list (list a b) (list b a)))))]
            [1 (list (pick '(fl- fl/ fl+ fl* flmin flmax)) (fl d) (fl d))]
            [1 `(flabs (fl* ,(fl d) ,(fl d)))]
            [1 `(flvector-ref flv (fxlogand ,(fx d) 3))]
            [1 `(bytevector-ieee-single-ref bv2 ,(* 4 (random 3)) ,(endianness))]
            [1 (let ([t (fresh)])
                 `(let ([,t ,(fl d)])
                    ,(parameterize ([fl-vars (cons t (fl-vars))]) (fl d))))]
            [1 (list (pick '(flfloor flround fltruncate flceiling flsqrt flsingle)) (fl d))]))))

  ; side effects are only in statement positions, because the order of
  ; evaluation is otherwise unspecified
  (define (statement)
    (choose
      [1 `(bytevector-s16-set! bv ,(index 32 2 1) ,(random-between -32768 32767) ,(endianness))]
      [1 `(bytevector-s32-set! bv ,(index 32 4 1) ,(random-between -32768 32767) ,(endianness))]
      [(if wide? 1 0)
       `(bytevector-u32-set! bv ,(index 32 4 1) (fxlogand ,(fx 1) #xffffffff) ,(endianness))]
      [1 `(bytevector-u8-set! bv ,(index 32 1 1) (fxlogand ,(fx 1) 255))]
      [1 `(fxvector-set! fxv (fxlogand ,(fx 1) 7) ,(fx 1))]
      [1 `(set-box! bx ,(fx 1))]
      [1 `(vector-set! vec 1 ,(fx 1))]
      [1 `(flvector-set! flv (fxlogand ,(fx 1) 3) ,(fl 1))]
      ; the bits of a NaN are unspecified
      [1 (let ([t (fresh)])
           `(let ([,t ,(fl 1)])
              (bytevector-ieee-single-set! bv2 ,(* 4 (random 3))
                (if (fl= ,t ,t) ,t 0.0)
                ,(endianness))))]))

  (define (body n)
    (if (= n 0)
        (choose
          [1 (fl 2)]
          [1 `(if ,(test 2) ',(constant) ',(constant))]
          [1 (fx 2)])
        (let ([t (fresh)])
          (choose
            [2 `(let ([,t ,(fx 2)])
                  ,(parameterize ([fx-vars (cons* t t (fx-vars))]) (body (- n 1))))]
            [1 `(let ([,t ,(fl 2)])
                  ,(parameterize ([fl-vars (cons* t t (fl-vars))]) (body (- n 1))))]
            [2 `(let ([,t ,(choose [1 (fx 2)] [1 '(unbox bx)] [1 '(vector-ref vec 1)])])
                  (if (,@(pick '((box-cas! bx) (vector-cas! vec 1)))
                       ,(choose [2 t] [1 (pick (fx-vars))])
                       ,(fx 1))
                      ,(parameterize ([fx-vars (cons* t t (fx-vars))]) (body (quotient n 2)))
                      ,(parameterize ([fx-vars (cons* t t t (fx-vars))]) (body (- n 1)))))]
            [1 `(begin ,(statement) ,(body (- n 1)))]))))

  ;; selects the safe or unsafe variant of each primitive explicitly
  (define (specialize e level)
    (let f ([e e])
      (cond
        [(not (pair? e)) e]
        [(eq? (car e) 'quote) e]
        [(eq? (car e) 'let)
         `(let ,(map (lambda (b) (list (car b) (f (cadr b)))) (cadr e)) ,(f (caddr e)))]
        [(memq (car e) '(if begin)) (cons (car e) (map f (cdr e)))]
        [else `(($primitive ,level ,(car e)) ,@(map f (cdr e)))])))

  (define (make-objects)
    (list (fxvector 1 2 3 -4 5 (greatest-fixnum) 7 8)
          (bytevector 1 200 3 4 255 128 7 8 9 250 11 12 13 14 255 16
                      17 18 19 20 21 222 23 24 25 26 27 128 29 30 31 32)
          (make-bytevector 16 0)
          (flvector 1.0 -0.0 3.5 +nan.0)
          (vector 1 5 9)
          (box 5)))

  ;; returns the result and the final contents of the objects
  (define (run p args)
    (value-or-exception
      (let* ([objects (make-objects)]
             [v (apply p (append args objects))])
        (cons v objects))))

  (define (random-arithmetic-case)
    (set! counter 0)
    (let* ([e (parameterize ([fx-vars '(x y z)] [fl-vars '(f g h)])
                (body (random 8)))]
           [args* (repeat 4 (list (random-fixnum) (random-fixnum) (choose [1 5] [1 (random-fixnum)])
                                  (random-flonum) (random-flonum) (random-flonum)))]
           [make-proc (lambda (e) `(lambda (x y z f g h fxv bv bv2 flv vec bx) ,e))]
           [reference (interpret-safe (make-proc e))]
           [expected* (map (lambda (args) (run reference args)) args*)])
      (ormap
        (lambda (level optimize?)
          (let ([p (value-or-exception
                     (compile-with level optimize? (make-proc (specialize e level))))])
            (if (exception-result? p)
                (list 'level level 'optimize? optimize? 'compiler p 'expression (make-proc e))
                (ormap
                  (lambda (args expected)
                    (and (not (exception-result? expected))
                         (let ([got (run p args)])
                           (and (not (equal? got expected))
                                (list 'level level 'optimize? optimize? 'expected expected 'got got
                                      'expression (make-proc e) 'arguments args)))))
                  args* expected*))))
        '(2 3 3)
        '(#f #f #t)))))

(mat random-arithmetic
  (run-random-cases 'random-arithmetic 1500 random-arithmetic-case)
)

;;; ------------------------------------------------------------------------
;;; Single primitive applications, with a mixture of constant and variable
;;; arguments, and sometimes with an argument of the wrong type

(module (random-primitive-case)
  (define applications
    '(
      (fx+ fx fx) (fx- fx fx) (fx* fx fx) (fx+ fx fx fx) (fx- fx fx fx) (fx* fx fx fx)
      (fx- fx) (fx+/wraparound fx fx) (fx-/wraparound fx fx) (fx*/wraparound fx fx)
      (fx-/wraparound fx) (fxsll/wraparound fx sh) (fxquotient fx nz) (fxremainder fx nz)
      (fxmodulo fx nz) (fx/ fx nz) (fxdiv fx nz) (fxmod fx nz) (fxdiv0 fx nz)
      (fxmod0 fx nz) (quotient int nzi) (remainder int nzi) (modulo int nzi) (div int nzi)
      (mod int nzi) (div0 int nzi) (mod0 int nzi) (quotient fx nz) (remainder fx nz)
      (modulo fx nz) (fxsll fx sh) (fxsra fx sh) (fxsrl fx sh) (fxarithmetic-shift fx sh)
      (fxarithmetic-shift-left fx sh) (fxarithmetic-shift-right fx sh) (fxlogand fx fx)
      (fxlogor fx fx) (fxlogxor fx fx) (fxlognot fx) (fxif fx fx fx) (fxlogtest fx fx)
      (fxlogbit? sh fx) (fxlogbit0 sh fx) (fxlogbit1 sh fx) (fxbit-set? fx sh)
      (fxlength fx) (fxfirst-bit-set fx) (fxbit-count fx) (fxpopcount nfx)
      (fxpopcount32 nfx) (fxpopcount16 nfx) (fxbit-field fx sh sh) (fxcopy-bit fx sh ix)
      (fxcopy-bit-field fx sh sh fx) (fxrotate-bit-field fx sh sh sh)
      (fxreverse-bit-field fx sh sh) (fxmin fx fx) (fxmax fx fx) (fxabs fx) (fx1+ fx)
      (fx1- fx) (fxzero? fx) (fxpositive? fx) (fxnegative? fx) (fxnonpositive? fx)
      (fxnonnegative? fx) (fxeven? fx) (fxodd? fx) (fx= fx fx) (fx< fx fx) (fx> fx fx)
      (fx<= fx fx) (fx>= fx fx) (fx< fx fx fx) (fx>= fx fx fx) (fx= fx fx fx) (fx=? fx fx)
      (fx<? fx fx fx) (+ num num) (- num num) (* num num) (/ num nzi) (+ num num num)
      (- num num num) (* num num num) (- num) (/ nzi) (+ num) (* num) (1+ num) (1- num)
      (-1+ num) (add1 num) (sub1 num) (abs real) (sqrt real) (= num num) (< real real)
      (> real real) (<= real real) (>= real real) (= num num num) (< real real real)
      (>= real real real) (zero? num) (positive? real) (negative? real)
      (nonpositive? real) (nonnegative? real) (even? int) (odd? int) (logand int int)
      (logor int int) (logxor int int) (lognot int) (logtest int int) (logbit? sh int)
      (logbit0 sh int) (logbit1 sh int) (bitwise-and int int int)
      (bitwise-arithmetic-shift int sh) (bitwise-arithmetic-shift-left int sh)
      (bitwise-arithmetic-shift-right int sh) (ash int sh)
      (bitwise-bit-count int) (bitwise-length int) (integer-length int)
      (bitwise-bit-set? int sh) (bitwise-first-bit-set int) (bitwise-if int int int)
      (bitwise-not int) (min real real) (max real real) (fl+ fl fl) (fl- fl fl)
      (fl* fl fl) (fl/ fl fl) (fl+ fl fl fl) (fl- fl fl fl) (fl* fl fl fl) (fl/ fl fl fl)
      (fl- fl) (fl/ fl) (fl+ fl) (fl* fl) (flabs fl) (flsqrt fl) (flmin fl fl)
      (flmax fl fl) (flmin fl fl fl) (flmax fl fl fl) (flmin fl) (flfloor fl)
      (flceiling fl) (flround fl) (fltruncate fl) (flsingle fl) (flexpt fl fl)
      (flatan fl fl) (flatan fl) (fllog fl fl) (fllog fl) (flexp fl) (flhypot fl fl)
      (flfma fl fl fl) (fltanh fl) (flsinh fl) (flcosh fl) (flnextafter fl fl) (flexp2 fl)
      (fllog2 fl) (flexpm1 fl) (fllog1p fl) (flsin fl) (flasin fl) (fl= fl fl) (fl< fl fl)
      (fl> fl fl) (fl<= fl fl) (fl>= fl fl) (fl= fl fl fl) (fl< fl fl fl) (fl> fl fl fl)
      (fl<= fl fl fl) (fl>= fl fl fl) (fl=? fl fl) (fl<? fl fl fl) (fl= fl) (fl< fl)
      (flzero? fl) (flpositive? fl) (flnegative? fl) (flnonpositive? fl)
      (flnonnegative? fl) (flinteger? fl) (flnan? fl) (flinfinite? fl) (flfinite? fl)
      (fleven? fl) (flodd? fl) (fixnum->flonum fx) (real->flonum real) (flonum->fixnum fl)
      (exact->inexact num) (inexact num) (inexact->exact num) (exact num) (real-part num)
      (imag-part num) (cfl+ num num) (cfl* num num) (cfl= num num) (cfl- num)
      (cfl-conjugate num) (fl-make-rectangular fl fl) (magnitude num) (nan? real)
      (infinite? real) (finite? real) (number? any) (number? num) (complex? any)
      (real? num) (rational? num) (integer? num) (exact? num) (inexact? num) (fixnum? any)
      (bignum? any) (ratnum? num) (flonum? num) (cflonum? num) (real-valued? num)
      (integer-valued? num) (rational-valued? num) (char=? ch ch) (char<? ch ch)
      (char>? ch ch) (char<=? ch ch ch) (char>=? ch ch ch) (char<? ch ch ch)
      (r6rs:char<? ch ch) (char->integer ch) (integer->char u8) (char- ch ch)
      (eq? any any) (eqv? any any) (equal? any any) (eqv? num num) (eqv? fl fl)
      (equal? num num) (equal? lst lst) (not any) (null? any) (pair? any) (symbol? any)
      (string? any) (vector? any) (boolean? any) (char? any) (list? any) (eof-object? any)
      (atom? any) (procedure? any) (bytevector? any) (memq any lst) (memv fx lst)
      (member fx lst) (append lst lst) (append lst lst lst) (length lst) (list? lst)
      (list-ref lst ix) (list-tail lst ix) (reverse lst) (car lst) (cdr lst) (cadr lst)
      (cddr lst) (caddr lst) (list any any any) (cons* any any lst) (list-copy lst)
      (last-pair lst) (list-head lst ix) (string-ref str ix) (string-set! str ix ch)
      (string-length str) (string-fill! str ch) (string-truncate! str ix)
      (make-string n ch) (string ch ch ch) (string-append str str) (substring str ix ix)
      (string-copy str) (string=? str str) (string<? str str) (vector-ref vec ix)
      (vector-set! vec ix any) (vector-length vec) (make-vector n any)
      (vector any any any) (vector-copy vec) (vector-copy vec ix ix)
      (vector-set/copy vec ix any) (vector-append vec vec) (vector-append vec vec vec)
      (vector-append vec) (immutable-vector-append vec vec)
      (immutable-vector-append vec vec vec) (immutable-vector-copy vec)
      (immutable-vector-copy vec ix ix) (immutable-vector-set/copy vec ix any)
      (vector->immutable-vector vec) (vector-set-fixnum! vec ix fx) (vector-fill! vec any)
      (fxvector-ref fxv ix) (fxvector-set! fxv ix fx)
      (fxvector-length fxv) (make-fxvector n fx) (fxvector-fill! fxv fx) (fxvector fx fx)
      (flvector-ref flv ix) (flvector-set! flv ix fl) (flvector-length flv)
      (make-flvector n) (make-flvector n fl) (flvector fl fl) (bytevector b b b)
      (bytevector b b b b b b b) (bytevector b b b b b b b b b b b) (make-bytevector n b)
      (bytevector-fill! bv b) (bytevector-length bv) (bytevector-truncate! bv n)
      (bytevector-copy! bv ix bv ix ix) (string-copy! str ix str ix ix)
      (bytevector-u8-ref bv n) (bytevector-s8-ref bv n) (bytevector-u8-set! bv n u8)
      (bytevector-s8-set! bv n s8) (bytevector-s16-ref bv ix en)
      (bytevector-u16-ref bv ix en) (bytevector-s24-ref bv ix en)
      (bytevector-u24-ref bv ix en) (bytevector-s32-ref bv ix en)
      (bytevector-u32-ref bv ix en) (bytevector-s40-ref bv ix en)
      (bytevector-u40-ref bv ix en) (bytevector-s48-ref bv ix en)
      (bytevector-u48-ref bv ix en) (bytevector-s56-ref bv ix en)
      (bytevector-u56-ref bv ix en) (bytevector-s64-ref bv ix en)
      (bytevector-u64-ref bv ix en) (bytevector-s16-native-ref bv ix2)
      (bytevector-u16-native-ref bv ix2) (bytevector-s32-native-ref bv ix4)
      (bytevector-u32-native-ref bv ix4) (bytevector-s64-native-ref bv ix8)
      (bytevector-u64-native-ref bv ix8) (bytevector-ieee-double-native-ref bv ix8)
      (bytevector-ieee-single-native-ref bv ix4) (bytevector-ieee-double-ref bv ix en)
      (bytevector-ieee-single-ref bv ix en)
      (bytevector-ieee-double-native-set! bv ix8 real)
      (bytevector-ieee-single-native-set! bv ix4 real)
      (bytevector-ieee-double-set! bv ix real en)
      (bytevector-ieee-single-set! bv ix real en) (bytevector-s16-set! bv ix w16 en)
      (bytevector-u16-set! bv ix w16 en) (bytevector-s24-set! bv ix w24 en)
      (bytevector-u24-set! bv ix w24 en) (bytevector-s32-set! bv ix w32 en)
      (bytevector-u32-set! bv ix w32 en) (bytevector-s40-set! bv ix w40 en)
      (bytevector-u40-set! bv ix w40 en) (bytevector-s48-set! bv ix w48 en)
      (bytevector-u48-set! bv ix w48 en) (bytevector-s56-set! bv ix w56 en)
      (bytevector-u56-set! bv ix w56 en) (bytevector-s64-set! bv ix w64 en)
      (bytevector-u64-set! bv ix w64 en) (bytevector-s64-native-set! bv ix8 w64)
      (bytevector-u32-native-set! bv ix4 w32) (bytevector-sint-ref bv ix en szz)
      (bytevector-uint-ref bv ix en szz) (boolean=? bool bool) (boolean=? bool bool bool)
      (void)))

  (define (random-integer)
    (choose
      [1 (pick (list (+ (greatest-fixnum) 1) (- (least-fixnum) 1)
                     (expt 2 64) (- (expt 2 63)) (- (expt 2 64) 1)
                     (random (expt 10 30)) (- (random (expt 10 30)))))]
      [2 (random-fixnum)]))
  (define (nonzero n) (if (eqv? n 0) 3 n))
  (define (random-real)
    (choose [1 (random-flonum)] [1 (/ (random-fixnum) 7)] [3 (random-integer)]))
  ; in range for either a signed or an unsigned integer, or for only one of them
  (define (random-bits n)
    (random-between (- (expt 2 (- n 1))) (- (expt 2 n) 1)))

  (define (argument kind)
    (case kind
      [(fx) (random-fixnum)]
      [(nfx) (random 100)]
      [(sh) (random (fixnum-width))]
      [(nz) (nonzero (random-fixnum))]
      [(int) (random-integer)]
      [(nzi) (nonzero (random-integer))]
      [(fl) (random-flonum)]
      [(real) (random-real)]
      [(num) (choose [5 (random-real)] [1 (pick '(1+2i 1.0+2.0i -3.0+0.0i))])]
      [(ch) (pick '(#\a #\b #\A #\z #\nul #\xff #\x10ffff #\x3bb))]
      [(any) (pick (list 'a "ab" '(1 2) '() #t #f 1.5 3 (expt 2 70) #\a (vector 1 2) 1/2
                         (void) (eof-object)))]
      [(str) (pick '("" "a" "abc" "hello world"))]
      [(bv) (pick '(#vu8(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 255)
                    #vu8(255 254 253 252 251 250 249 248 247 246 245 244 243 242 241 240 128)))]
      [(vec) (pick '(#(1 2 3) #() #(a b c d e)))]
      [(fxv) (pick '(#vfx(1 2 3) #vfx(4)))]
      [(flv) (pick (list (flvector 1.0 2.0) (flvector 3.0 -0.0 4.0)))]
      [(ix) (random 5)]
      [(ix2) (* 2 (random 4))]
      [(ix4) (* 4 (random 3))]
      [(ix8) (* 8 (random 2))]
      [(n) (random 20)]
      [(szz) (random-between 1 8)]
      [(b) (random-between -128 255)]
      [(u8) (random 256)]
      [(s8) (random-between -128 127)]
      [(w16) (random-bits 16)]
      [(w24) (random-bits 24)]
      [(w32) (random-bits 32)]
      [(w40) (random-bits 40)]
      [(w48) (random-bits 48)]
      [(w56) (random-bits 56)]
      [(w64) (random-bits 64)]
      [(en) (pick '(big little))]
      [(bool) (pick '(#t #f))]
      [(lst) (pick '(() (1) (1 2 3) (a b c d e)))]
      [else (errorf 'random-primitives "unrecognized argument kind ~s" kind)]))

  (define (mutable? x)
    (or (string? x) (bytevector? x) (vector? x) (fxvector? x) (flvector? x)))
  (define (copy x)
    (cond
      [(string? x) (string-copy x)]
      [(bytevector? x) (bytevector-copy x)]
      [(vector? x) (vector-copy x)]
      [(fxvector? x) (fxvector-copy x)]
      [(flvector? x) (flvector-copy x)]
      [else x]))

  ;; returns an exception or a list of the result and the possibly mutated arguments
  (define (run p args)
    (let* ([args (map copy args)]
           [v (value-or-exception (apply p args))])
      (if (exception-result? v)
          v
          (cons v args))))

  ;; the operands of an overflow are reported in different ways
  (define (overflow-message s)
    (let* ([key "fixnum overflow"] [n (string-length key)])
      (let loop ([i 0])
        (cond
          [(> (+ i n) (string-length s)) s]
          [(string=? (substring s i (+ i n)) key) (substring s 0 (+ i n))]
          [else (loop (+ i 1))]))))

  (define (same? expected got)
    (define (same-value? x y)
      (or (equal? x y)
          ; for NaNs in complex numbers
          (and (cflonum? x) (cflonum? y) (equal? (format "~s" x) (format "~s" y)))))
    (cond
      [(or (exception-result? expected) (exception-result? got))
       (and (exception-result? expected)
            (exception-result? got)
            (equal? (overflow-message (cadr expected)) (overflow-message (cadr got))))]
      ; the result of an effect is unspecified
      [(eq? (car expected) (void)) (andmap same-value? (cdr expected) (cdr got))]
      [else (andmap same-value? expected got)]))

  (define (random-primitive-case)
    (let* ([application (pick applications)]
           [name (car application)]
           [kinds (cdr application)]
           [wrong (and (pair? kinds) (= 0 (random 4)) (random (length kinds)))]
           [args (map (lambda (kind i) (argument (if (eqv? i wrong) 'any kind)))
                      kinds (iota (length kinds)))]
           [vars (map (lambda (i) (string->symbol (format "x~a" i))) (iota (length args)))]
           ; cp0 combines constants in these operations, even when that changes
           ; the order of inexact operations and so the rounding
           [reassociated? (and (memq name '(+ - * fl+ fl- fl* fl/))
                               (> (length args) 2)
                               (ormap (lambda (x) (and (number? x) (inexact? x))) args))]
           [operands (map (lambda (x arg)
                            (cond
                              [(and (not (mutable? arg)) (not reassociated?) (< (random 3) 2))
                               `(quote ,arg)]
                              ; can be an unboxed argument, which has no identity
                              [(and (flonum? arg) (not (eq? name 'eq?)) (= 0 (random 3))) `(#3%fl* ,x 1.0)]
                              [else x]))
                          vars args)]
           [expected (run (interpret-safe `($primitive 2 ,name)) args)])
      (ormap
        (lambda (level optimize?)
          (and (not (and (= level 3) (or wrong (exception-result? expected))))
               (let* ([e `(lambda ,vars (($primitive ,level ,name) ,@operands))]
                      [p (value-or-exception (compile-with level optimize? e))]
                      [got (if (procedure? p) (run p args) p)])
                 (and (not (same? expected got))
                      (list 'level level 'optimize? optimize? 'expected expected 'got got
                            'expression e 'arguments args)))))
        '(2 3 3)
        '(#f #f #t)))))

(mat random-primitives
  (run-random-cases 'random-primitives 6000 random-primitive-case)
)

;;; ------------------------------------------------------------------------
;;; Foreign-type fields at various offsets

(module (random-ftype-case)
  (define size 70000)
  (define filler #xA5)
  (define filler64 #xA5A5A5A5A5A5A5A5)

  (define (random-offset)
    (let ([n (choose
               [1 (random 600)]
               ; near the limits of instruction encodings
               [2 (+ (pick '(256 4096 8192 16384 32768 65536)) (random-between -24 23))]
               [1 (random (- size 8))])])
      (choose [1 n] [1 (* 8 (quotient n 8))])))

  ;; converts a value to bytes independently of ftypes
  (define (value->bytevector type len v endianness)
    (let ([bv (make-bytevector len)])
      (case type
        [(float) (bytevector-ieee-single-set! bv 0 v endianness)]
        [(double) (bytevector-ieee-double-set! bv 0 v endianness)]
        [else
         (if (< v 0)
             (bytevector-sint-set! bv 0 v endianness len)
             (bytevector-uint-set! bv 0 v endianness len))])
      bv))

  (define (fill! addr)
    (do ([i 0 (fx+ i 8)])
        ((fx= i size))
      (foreign-set! 'unsigned-64 addr i filler64)))

  ;; checks the bytes of the field and that no others have been changed
  (define (only-changed? addr offset bv)
    (let ([end (fx+ offset (bytevector-length bv))])
      (define (byte-okay? i)
        (eqv? (foreign-ref 'unsigned-8 addr i)
              (if (and (fx>= i offset) (fx< i end))
                  (bytevector-u8-ref bv (fx- i offset))
                  filler)))
      (let loop ([i 0])
        (or (fx= i size)
            (and (if (or (fx<= (fx+ i 8) offset) (fx>= i end))
                     (eqv? (foreign-ref 'unsigned-64 addr i) filler64)
                     (andmap (lambda (j) (byte-okay? (fx+ i j))) (iota 8)))
                 (loop (fx+ i 8)))))))

  (define (random-ftype-case)
    (let* ([kind (pick '((integer-8 1 #t) (unsigned-8 1 #f) (integer-16 2 #t) (unsigned-16 2 #f)
                         (integer-32 4 #t) (unsigned-32 4 #f) (integer-64 8 #t) (unsigned-64 8 #f)
                         (float 4) (float 4) (double 8) (double 8)))]
           [type (car kind)]
           [len (cadr kind)]
           [v (cond
                [(null? (cddr kind)) (/ (random-between -100000 100000) 8.0)]
                [(caddr kind) (random-between (- (expt 2 (- (* 8 len) 1))) (- (expt 2 (- (* 8 len) 1)) 1))]
                [else (random (expt 2 (* 8 len)))])]
           [endianness (pick '(big little))]
           [offset (random-offset)]
           ; the ftype pointer does not always refer to the start of the memory
           [start (if (> offset 200) (choose [1 0] [1 (random 200)]) 0)]
           [ftype `(endian ,endianness
                     (packed (struct [pad (array ,(- offset start) unsigned-8)] [f ,type])))]
           [level (pick '(2 3))]
           [make-proc (lambda (e)
                        (compile-with level #t
                          `(lambda (addr v)
                             (define-ftype T ,ftype)
                             (let ([p (make-ftype-pointer T addr)])
                               ,e))))]
           [bv (value->bytevector type len v endianness)]
           [addr (foreign-alloc size)])
      (fill! addr)
      ((make-proc '(ftype-set! T (f) p v)) (+ addr start) v)
      (let ([set-okay? (only-changed? addr offset bv)])
        (do ([i 0 (fx+ i 1)])
            ((fx= i len))
          (foreign-set! 'unsigned-8 addr (fx+ offset i) (bytevector-u8-ref bv i)))
        (let ([got ((make-proc '(ftype-ref T (f) p)) (+ addr start) v)])
          (foreign-free addr)
          (and (not (and set-okay? (eqv? got v)))
               (list (if set-okay? 'ftype-ref 'ftype-set!) 'level level 'ftype ftype
                     'value v 'start start 'ref-result got)))))))

(mat random-ftype
  (run-random-cases 'random-ftype 500 random-ftype-case)
)

;;; ------------------------------------------------------------------------
;;; Foreign signatures.  Each signature is used for a call from a
;;; foreign-procedure to a foreign-callable with the same signature and, if
;;; the C compiler is run by a Unix-style command, also for a call from a
;;; foreign-procedure to C and from C to a foreign-callable.

(module (random-foreign-test)
  ;; A type is a base type name or
  ;;    (array <n> <type>)
  ;;    (struct [<field> <type>] ...)
  ;;    (union [<field> <type>] ...)
  ;;    (bits [<field> <signedness> <width>] ...), where the widths add up to
  ;;                                               8, 16, 32, or 64
  ;;    (packed <type>), only for a whole argument or result
  (define base-types
    '((integer-8 "int8_t" 8 #t) (unsigned-8 "uint8_t" 8 #f)
      (integer-16 "int16_t" 16 #t) (unsigned-16 "uint16_t" 16 #f)
      (integer-32 "int32_t" 32 #t) (unsigned-32 "uint32_t" 32 #f)
      (integer-64 "int64_t" 64 #t) (unsigned-64 "uint64_t" 64 #f)
      (float "float" 32) (double "double" 64)))
  (define (base-info type) (cdr (assq type base-types)))
  (define (base-c-name type) (car (base-info type)))

  ;; most leaves have this type, if it is not #f, to get homogeneous
  ;; floating-point aggregates
  (define favorite (make-parameter #f))

  (define (random-base)
    (if (and (favorite) (< (random 25) 24))
        (favorite)
        (choose [1 'float] [1 'double] [2 (car (pick base-types))])))
  (define (make-fields n make)
    (map (lambda (i) (list (string->symbol (format "f~a" i)) (make))) (iota n)))

  (define (random-type d)
    (if (= d 0)
        (random-base)
        (let ([sub (lambda () (random-type (- d 1)))])
          (choose
            [12 (random-base)]
            [3 `(array ,(random-between 1 4) ,(sub))]
            [2 `(union ,@(make-fields (random-between 1 3) sub))]
            [(if (favorite) 0 1)
             (let ([signedness (pick '(signed unsigned))])
               (let loop ([left (pick '(8 16 32 64))] [i 0] [f* '()])
                 (if (= left 0)
                     `(bits ,@(reverse f*))
                     (let ([width (if (< i 4) (random-between 1 left) left)])
                       (loop (- left width) (+ i 1)
                             (cons (list (string->symbol (format "f~a" i)) signedness width) f*))))))]
            [2 `(struct ,@(make-fields (random-between 1 3) sub))]))))

  (define (random-aggregate)
    (let ([type (parameterize ([favorite (pick '(#f #f float float double))])
                  (choose
                    [1 `(union ,@(make-fields (random-between 1 4) (lambda () (random-type 1))))]
                    [4 (let ([type `(struct ,@(make-fields (random-between 1 4)
                                                (lambda () (random-type (pick '(0 0 1 2))))))])
                         (if (= 0 (random 8)) `(packed ,type) type))]))])
      (if (<= (type-size type) 40) type (random-aggregate))))

  ;; an approximation that ignores padding
  (define (type-size type)
    (if (symbol? type)
        (quotient (cadr (base-info type)) 8)
        (case (car type)
          [(array) (* (cadr type) (type-size (caddr type)))]
          [(struct) (apply + (map type-size (map cadr (cdr type))))]
          [(union) (apply max (map type-size (map cadr (cdr type))))]
          [(bits) (quotient (apply + (map caddr (cdr type))) 8)]
          [(packed) (type-size (cadr type))])))

  (define (random-value type)
    (let ([info (base-info type)])
      (if (null? (cddr info))
          (/ (random-between (- (expt 2 20)) (expt 2 20)) 8.0)
          (random-bits-value (cadr info) (caddr info)))))
  (define (random-bits-value width signed?)
    (let ([lo (if signed? (- (expt 2 (- width 1))) 0)]
          [hi (- (expt 2 (if signed? (- width 1) width)) 1)])
      (choose [1 lo] [1 hi] [2 (random-between lo hi)])))

  ;; returns a list of (<path> . <value>), choosing one member of each union
  (define (random-leaves type)
    (define (extend step leaves)
      (map (lambda (leaf) (cons (cons step (car leaf)) (cdr leaf))) leaves))
    (if (symbol? type)
        (list (cons '() (random-value type)))
        (case (car type)
          [(array)
           (apply append
             (map (lambda (i) (extend i (random-leaves (caddr type)))) (iota (cadr type))))]
          [(struct)
           (apply append
             (map (lambda (f) (extend (car f) (random-leaves (cadr f)))) (cdr type)))]
          [(union)
           (let ([f (pick (cdr type))])
             (extend (car f) (random-leaves (cadr f))))]
          [(bits)
           (map (lambda (f)
                  (cons (list (car f)) (random-bits-value (caddr f) (eq? (cadr f) 'signed))))
                (cdr type))]
          [(packed) (random-leaves (cadr type))])))

  ;; An item is an argument or a result.  For an aggregate, `id` is the name of
  ;; the type in both Scheme and C.
  (define-record-type item
    (fields id type leaves)
    (nongenerative))
  (define (aggregate? item) (and (item-id item) #t))
  (define (scalar-value item) (cdar (item-leaves item)))
  (define (scheme-type item)
    (if (aggregate? item) `(& ,(item-id item)) (item-type item)))
  (define (c-type item)
    (if (aggregate? item) (symbol->string (item-id item)) (base-c-name (item-type item))))

  ;; `fixed` is the number of arguments before the variable ones, or #f
  (define-record-type signature
    (fields seed args result fixed collect-safe?)
    (nongenerative))

  (define (random-signature seed)
    (define n (pick '(0 1 2 3 4 5 6 7 8 9 10 12 16)))
    (define aggregates (pick '(10 40 80)))
    (define counter 0)
    (define (make-aggregate)
      (let ([type (random-aggregate)])
        (set! counter (+ counter 1))
        (make-item (string->symbol (format "T~a_~a" seed counter)) type (random-leaves type))))
    (define (make-scalar type) (make-item #f type (random-leaves type)))
    (define fixed (and (>= n 2) (= 0 (random 8)) (random-between 1 (- n 1))))
    (define (make-argument i)
      (cond
        [(< (random 100) aggregates) (make-aggregate)]
        [(and fixed (>= i fixed)) ; only types that C does not promote
         (make-scalar (pick '(double integer-32 unsigned-32 integer-64 unsigned-64)))]
        [else (make-scalar (random-base))]))
    (make-signature seed
      (map make-argument (iota n))
      (choose [1 #f] [5 (make-aggregate)] [4 (make-scalar (random-base))])
      fixed
      (= 0 (random 3))))

  (define (signature-items sig)
    (if (signature-result sig)
        (cons (signature-result sig) (signature-args sig))
        (signature-args sig)))
  (define (argument-names sig)
    (map (lambda (i) (string->symbol (format "a~a" i))) (iota (length (signature-args sig)))))

  ;; ---------------------------- C ----------------------------

  (define (c-declaration type name)
    (define (c-fields type)
      (format "~{~a ~}" (map (lambda (f) (c-declaration (cadr f) (symbol->string (car f)))) (cdr type))))
    (if (symbol? type)
        (format "~a ~a;" (base-c-name type) name)
        (case (car type)
          [(array) (c-declaration (caddr type) (format "~a[~a]" name (cadr type)))]
          [(struct union) (format "~a { ~a} ~a;" (car type) (c-fields type) name)]
          [(bits)
           (let ([size (apply + (map caddr (cdr type)))])
             (format "struct { ~{~a ~}} ~a;"
               (map (lambda (f)
                      (format "~aint~a_t ~a : ~a;" (if (eq? (cadr f) 'signed) "" "u") size (car f) (caddr f)))
                    (cdr type))
               name))])))

  (define (c-typedef item)
    (let ([type (item-type item)])
      (if (eq? (car type) 'packed)
          (format "#pragma pack(push, 1)\ntypedef ~a\n#pragma pack(pop)\n"
            (c-declaration (cadr type) (c-type item)))
          (format "typedef ~a\n" (c-declaration type (c-type item))))))

  (define (c-value v)
    (cond
      [(flonum? v) (number->string v)]
      [(= v (- (expt 2 63))) "(-9223372036854775807LL - 1)"]
      [(>= v (expt 2 63)) (format "~aULL" v)]
      [else (format "~aLL" v)]))
  (define (c-path path)
    (format "~{~a~}" (map (lambda (x) (if (symbol? x) (format ".~a" x) (format "[~a]" x))) path)))
  (define (c-set name item)
    (format "~{~a~}"
      (map (lambda (leaf) (format "  ~a~a = ~a;\n" name (c-path (car leaf)) (c-value (cdr leaf))))
           (item-leaves item))))
  (define (c-check name item code)
    (format "~{~a~}"
      (map (lambda (leaf)
             (format "  if (!(~a~a == ~a)) random_foreign_error = ~a;\n"
               name (c-path (car leaf)) (c-value (cdr leaf)) code))
           (item-leaves item))))

  (define (procedure-name sig) (format "random_procedure_~a" (signature-seed sig)))
  (define (callback-name sig) (format "random_callback_~a" (signature-seed sig)))

  ;; for a mismatch, `random_foreign_error` is set to the argument number, starting
  ;; with 1, or to -1 for the result
  (define (print-c-functions sig)
    (let* ([args (signature-args sig)]
           [names (argument-names sig)]
           [fixed (or (signature-fixed sig) (length args))]
           [result (signature-result sig)]
           [result-type (if result (c-type result) "void")]
           [comma-separated (lambda (ls) (if (null? ls) "void" (format "~{~a~^, ~}" ls)))])
      (for-each (lambda (item) (when (aggregate? item) (display (c-typedef item))))
                (signature-items sig))
      ; called from Scheme
      (printf "~a ~a(~a~a) {\n" result-type (procedure-name sig)
        (comma-separated
          (map (lambda (arg name) (format "~a ~a" (c-type arg) name))
               (list-head args fixed) (list-head names fixed)))
        (if (signature-fixed sig) ", ..." ""))
      (when (signature-fixed sig)
        (printf "  va_list ap;\n  va_start(ap, ~a);\n" (list-ref names (- fixed 1)))
        (for-each
          (lambda (arg name) (printf "  ~a ~a = va_arg(ap, ~a);\n" (c-type arg) name (c-type arg)))
          (list-tail args fixed) (list-tail names fixed))
        (printf "  va_end(ap);\n"))
      (for-each (lambda (arg name i) (display (c-check name arg i)))
                args names (map 1+ (iota (length args))))
      (when result
        (printf "  ~a r;\n  memset(&r, 0x5a, sizeof(r));\n~a  return r;\n" result-type (c-set "r" result)))
      (printf "}\n")
      ; calls Scheme
      (printf "void ~a(~a (*callback)(~a~a)) {\n" (callback-name sig) result-type
        (comma-separated (map c-type (list-head args fixed)))
        (if (signature-fixed sig) ", ..." ""))
      (for-each
        (lambda (arg name)
          (printf "  ~a ~a;\n  memset(&~a, 0x5a, sizeof(~a));\n~a" (c-type arg) name name name (c-set name arg)))
        args names)
      (printf "  ~acallback(~{~a~^, ~});\n" (if result (format "~a r = " result-type) "") names)
      (when result (display (c-check "r" result -1)))
      (printf "}\n")))

  (define (compile-c sigs)
    (let ([file.c "testfile-random.c"] [file.so "testfile-random.so"])
      (with-output-to-file file.c
        (lambda ()
          (printf "#include <stdint.h>\n#include <stdarg.h>\n#include <string.h>\n")
          (printf "static int random_foreign_error;\n")
          (printf "int get_random_foreign_error(void) {\n")
          (printf "  int e = random_foreign_error; random_foreign_error = 0; return e;\n}\n")
          (for-each print-c-functions sigs))
        'replace)
      (unless (= 0 (system (format "~a ~a -w -o ~a ~a ~a"
                             (getenv "FTYPE_CC") (or (getenv "FTYPE_CFLAGS") "")
                             file.so file.c (or (getenv "FTYPE_LDFLAGS") ""))))
        (errorf 'random-foreign "C compilation failed"))
      (load-shared-object (format "./~a" file.so))))

  ;; -------------------------- Scheme --------------------------

  (define canary #x5a5a5a5a)

  ;; `report!` and `get-error` are variables in the generated expression
  (define (set-fields name item)
    (map (lambda (leaf) `(ftype-set! ,(item-id item) ,(car leaf) ,name ,(cdr leaf)))
         (item-leaves item)))
  (define (check-item name item where)
    (if (aggregate? item)
        (map (lambda (leaf)
               `(let ([v (ftype-ref ,(item-id item) ,(car leaf) ,name)])
                  (unless (eqv? v ,(cdr leaf)) (report! '(,where ,@(car leaf)) ',(cdr leaf) v))))
             (item-leaves item))
        `((unless (eqv? ,name ,(scalar-value item))
            (report! ',where ',(scalar-value item) ,name)))))

  (define (conventions sig)
    `(,@(if (signature-collect-safe? sig) '(__collect_safe) '())
      ,@(if (signature-fixed sig) `((__varargs_after ,(signature-fixed sig))) '())))
  (define (argument-types sig) (map scheme-type (signature-args sig)))
  (define (result-type sig)
    (if (signature-result sig) (scheme-type (signature-result sig)) 'void))

  (define (callable-expression sig)
    (let ([result (signature-result sig)] [names (argument-names sig)])
      `(foreign-callable ,@(conventions sig)
         (lambda (,@(if (and result (aggregate? result)) '(r) '()) ,@names)
           ,@(pick '(() ((collect 0 1)) ((make-vector 1000 0))))
           ,@(apply append
               (map (lambda (name arg) (check-item name arg `(callable ,name)))
                    names (signature-args sig)))
           ,@(cond
               [(not result) '((void))]
               [(aggregate? result) (append (set-fields 'r result) '((void)))]
               [else (list (scalar-value result))]))
         ,(argument-types sig)
         ,(result-type sig))))

  ;; `entry` is an expression for the address or name of the procedure
  (define (call-expression sig entry where)
    (let* ([result (signature-result sig)] [args (signature-args sig)] [names (argument-names sig)]
           [allocate (lambda (item extra)
                       `(make-ftype-pointer ,(item-id item)
                          (foreign-alloc (+ (ftype-sizeof ,(item-id item)) ,extra))))]
           [aggregates (filter (lambda (b) (aggregate? (cdr b))) (map cons names args))]
           [call `(p ,@names)])
      `(let ([p (foreign-procedure ,@(conventions sig) ,entry ,(argument-types sig) ,(result-type sig))]
             ,@(map (lambda (name arg)
                      (list name (if (aggregate? arg) (allocate arg 0) (scalar-value arg))))
                    names args))
         ,@(apply append (map (lambda (b) (set-fields (car b) (cdr b))) aggregates))
         ,(cond
            [(not result) call]
            [(aggregate? result)
             (let ([id (item-id result)])
               `(let ([r ,(allocate result 4)])
                  (foreign-set! 'unsigned-32 (ftype-pointer-address r) (ftype-sizeof ,id) ,canary)
                  (p r ,@names)
                  ,@(check-item 'r result where)
                  (unless (eqv? (foreign-ref 'unsigned-32 (ftype-pointer-address r) (ftype-sizeof ,id)) ,canary)
                    (report! '(,where overrun) #f #f))
                  (foreign-free (ftype-pointer-address r))))]
            [else `(let ([r ,call]) ,@(check-item 'r result where))])
         ,@(map (lambda (b) `(foreign-free (ftype-pointer-address ,(car b)))) aggregates))))

  (define (test-expression sig c?)
    `(lambda (report! get-error)
       ,@(map (lambda (item) `(define-ftype ,(item-id item) ,(item-type item)))
              (filter aggregate? (signature-items sig)))
       (let* ([callable ,(callable-expression sig)]
              [entry (begin (lock-object callable) (foreign-callable-entry-point callable))])
         ,(call-expression sig 'entry 'callable-result)
         ,@(if c?
               `(,(call-expression sig (procedure-name sig) 'c-result)
                 (let ([e (get-error)])
                   (unless (eqv? e 0) (report! 'c-argument 0 e)))
                 ((foreign-procedure ,@(if (signature-collect-safe? sig) '(__collect_safe) '())
                    ,(callback-name sig) (void*) void)
                  entry)
                 (let ([e (get-error)])
                   (unless (eqv? e 0) (report! 'callable-result-in-c 0 e))))
               '())
         (unlock-object callable))))

  ;; returns #f or a description of a failure
  (define (run-signature sig c? get-error)
    (let ([problems '()] [e (test-expression sig c?)] [level (pick '(2 3))])
      (define (report! where expected got)
        (set! problems (cons (list where 'expected expected 'got got) problems)))
      (let ([v (value-or-exception ((compile-with level #t e) report! get-error))])
        (when (exception-result? v) (report! 'exception #f v)))
      (and (pair? problems)
           (list 'problems (reverse problems)
                 'signature `(,@(conventions sig) ,(argument-types sig) ,(result-type sig))
                 'ftypes (map (lambda (item) (list (item-id item) (item-type item)))
                              (filter aggregate? (signature-items sig)))
                 'level level))))

  (define (random-foreign-test count)
    (let* ([first-seed (random-mat-parameter "RANDOM_MATS_SEED" 1)]
           [count (* count (random-mat-parameter "RANDOM_MATS_SCALE" 1))]
           [sigs (map (lambda (i)
                        (let ([seed (+ first-seed i)])
                          (with-random-seed seed (lambda () (random-signature seed)))))
                      (iota count))]
           [c? (and (getenv "FTYPE_CC") (equal? (getenv "FTYPE_TOOLCHAIN") "unix"))])
      (when c? (compile-c sigs))
      (let ([get-error (and c? (eval '(foreign-procedure "get_random_foreign_error" () int)))])
        (for-each
          (lambda (sig)
            (let* ([seed (signature-seed sig)]
                   [failure (with-random-seed seed (lambda () (run-signature sig c? get-error)))])
              (when failure
                (random-case-failure 'random-foreign seed failure))))
          sigs)
        #t))))

(mat random-foreign
  ; pb does not support all types
  (or (pb?) (random-foreign-test 200))
)
