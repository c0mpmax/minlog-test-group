;; bishop_x2_cont.scm
;; Constructive proof (in the sense of Errett Bishop) that f(x) = x^2
;; is continuous on R — i.e., uniformly continuous on every compact
;; subinterval [a0, b0] with an explicit modulus of continuity.

(set! COMMENT-FLAG #f)
(libload "nat.scm")
(libload "list.scm")
(libload "pos.scm")
(libload "int.scm")
(libload "rat.scm")
(libload "rea.scm")
(remove-var-name "k" "i" "j" "ml" "ij")
(libload "natpair.scm")
(libload "rsum.scm")
(libload "rseq.scm")
(libload "cont.scm")

;; Keep intermediate step logging quiet; turn COMMENT-FLAG on for (cdp) & output
(define (check-and-save name)
  (set! COMMENT-FLAG #t)
  (display (string-append "--- Verifying " name " with (cdp) ---"))
  (newline)
  (cdp)
  (save name)
  (set! COMMENT-FLAG #f))

;; ============================================================================
;; 1. Auxiliary bounds on arbitrary compact intervals [a0, b0]
;; ============================================================================

;; Helper: ~a <= abs a for all rationals a.
(set-goal "all a ~a<=abs a")
(cases)
(cases)
(assume "p" "q")
(use "Truth")
(assume "q")
(use "Truth")
(assume "p" "q")
(use "Truth")
(check-and-save "RatUMinusLeAbs")

;; For any a in [a0, b0], |a| <= max(|a0|, |b0|).
(set-goal "all a0,b0,a(a0<=a -> a<=b0 -> abs a<=abs a0 max abs b0)")
(assume "a0" "b0" "a" "a0<=a" "a<=b0")
(use "RatLeAbs")
;; Case 1: a <= abs a0 max abs b0
(use "RatLeTrans" (pt "b0"))
(use "a<=b0")
(use "RatLeTrans" (pt "abs b0"))
(use "Truth")
(use "RatMaxUB2")
;; Case 2: ~a <= abs a0 max abs b0
(use "RatLeTrans" (pt "~a0"))
(ng #t)
(use "a0<=a")
(use "RatLeTrans" (pt "abs a0"))
(use "RatUMinusLeAbs")
(use "RatMaxUB1")
(check-and-save "RatIntervalAbsBound")

;; Power-of-two exponent bounding |x + y| <= 2^(SqBoundPos a0 b0) on [a0, b0]:
;; Since max(|a0|, |b0|) <= 2^(cRatLeAbsBound(abs a0 max abs b0)),
;; for any x, y in [a0, b0] we have |x + y| <= |x| + |y| <= 2^k + 2^k = 2^(k+1).
(add-program-constant "SqBoundPos" (py "rat=>rat=>pos"))
(add-computation-rules
 "SqBoundPos a0 b0"
 "NatToPos(Succ(cRatLeAbsBound(abs a0 max abs b0)))")

(set-totality-goal "SqBoundPos")
(fold-alltotal)
(assume "a0")
(fold-alltotal)
(assume "b0")
(use "PosTotalVar")
(cdp)
(save-totality)

;; Lemma: max(|a0|, |b0|) + max(|a0|, |b0|) <= 2**(SqBoundPos a0 b0)
(set-goal
 "all a0,b0 (abs a0 max abs b0)+(abs a0 max abs b0)<=(2**(SqBoundPos a0 b0)#1)")
(assume "a0" "b0")
(use "RatLeTrans"
     (pt "(2**cRatLeAbsBound(abs a0 max abs b0)#1)+
          (2**cRatLeAbsBound(abs a0 max abs b0)#1)"))
(use "RatLeMonPlus")
(use "RatLeTrans" (pt "abs(abs a0 max abs b0)"))
(use "Truth")
(use "RatLeAbsBoundExFree")
(use "RatLeTrans" (pt "abs(abs a0 max abs b0)"))
(use "Truth")
(use "RatLeAbsBoundExFree")
(ng #t)
(simp "PosToNatToPosId")
(simp "PosExpTwoSucc")
(use "Truth")
(use "Truth")
(check-and-save "SqBoundPosProp")

;; Lemma: (2**q # 1) * (1 # 2**(p + q)) == (1 # 2**p)
(set-goal "all p,q (2**q#1)*(1#2**(p+q))<=(1#2**p)")
(assume "p" "q")
(ng #t)
(simp "<-" "PosExpTwoPosPlus")
(simp "PosTimesComm")
(use "Truth")
(check-and-save "RatPowCancelMod")

;; ============================================================================
;; 2. Formalization via Minlog's Bishop-continuous function type `Cont`
;; ============================================================================

(add-program-constant "SqCont" (py "rat=>rat=>cont"))
(add-computation-rules
 "SqCont a0 b0"
 "ContConstr a0 b0
             ([a,n]a*a)
             ([p]Zero)
             ([p]PosS(p+SqBoundPos a0 b0))
             0
             ((abs a0 max abs b0)*(abs a0 max abs b0))")

(set-totality-goal "SqCont")
(fold-alltotal)
(assume "a0")
(fold-alltotal)
(assume "b0")
(ng #t)
(intro 0)
(use "RatTotalVar")
(use "RatTotalVar")
(fold-alltotal)
(assume "a")
(fold-alltotal)
(assume "n")
(use "RatTotalVar")
(fold-alltotal)
(assume "p")
(use "NatTotalVar")
(fold-alltotal)
(assume "p")
(use "PosTotalVar")
(use "RatTotalVar")
(use "RatTotalVar")
(cdp)
(save-totality)

;; Theorem 1 (ContSq): For every compact interval [a0, b0], x |-> x^2 is in Cont.
(set-goal "all a0,b0 Cont(SqCont a0 b0)")
(assume "a0" "b0")
(intro 0)
;; (1) Pointwise Cauchyness of rational approximations ([n] a*a)
(assume "a" "a0<=a" "a<=b0")
(intro 0)
(ng #t)
(assume "p" "n" "m" "Useless1" "Useless2")
(simprat (pf "a*a+ ~(a*a)==0"))
(use "Truth")
(use "Truth")
;; (2) Uniform continuity on [a0, b0] with modulus om(p) = PosS(p + SqBoundPos a0 b0)
(ng #t)
(assume "a" "b" "p" "n" "a0<=a" "a<=b0" "a0<=b" "b<=b0" "Useless" "|a-b|Bd")
(simprat "<-" "RatEqvTimesPlusMinus")
(simp "RatAbsTimes")
(use "RatLeTrans" (pt "(2**(SqBoundPos a0 b0)#1)*(1#2**(p+SqBoundPos a0 b0))"))
(use "RatLeMonTimesTwo")
(use "Truth")
(use "Truth")
(use "RatLeTrans" (pt "abs a+abs b"))
(use "Truth")
(use "RatLeTrans" (pt "(abs a0 max abs b0)+(abs a0 max abs b0)"))
(use "RatLeMonPlus")
(use "RatIntervalAbsBound")
(use "a0<=a")
(use "a<=b0")
(use "RatIntervalAbsBound")
(use "a0<=b")
(use "b<=b0")
(use "SqBoundPosProp")
(use "|a-b|Bd")
(use "RatPowCancelMod")
;; (3) Monotonicity of Cauchy modulus al(p) = 0
(ng #t)
(strip)
(use "Truth")
;; (4) Monotonicity of continuity modulus om(p)
(ng #t)
(assume "p" "q" "p<=q")
(use "p<=q")
;; (5) Lower bound 0 <= a*a on [a0, b0]
(ng #t)
(strip)
(use "Truth")
;; (6) Upper bound a*a <= M*M on [a0, b0]
(ng #t)
(assume "a" "n" "a0<=a" "a<=b0")
(simp "<-" "RatAbsId")
(simp "RatAbsTimes")
(use "RatLeMonTimesTwo")
(use "Truth")
(use "Truth")
(use "RatIntervalAbsBound")
(use "a0<=a")
(use "a<=b0")
(use "RatIntervalAbsBound")
(use "a0<=a")
(use "a<=b0")
(use "Truth")
(check-and-save "ContSq")

;; ============================================================================
;; 3. Direct Bishop Continuity Theorem on Constructive Reals (Real x, Real y)
;;    with Automatic Program Extraction of the Modulus of Continuity!
;; ============================================================================

;; Algebraic identity on constructive reals: x*x - y*y === (x + y)*(x - y)
(set-goal "all x,y(Real x -> Real y -> x*x+ ~(y*y)===(x+y)*(x+ ~y))")
(assert "all x,y(Real x -> Real y -> x*x+ ~(y*y)=+=(x+y)*(x+ ~y))")
(cases)
(assume "as" "M")
(cases)
(assume "bs" "N" "Rx" "Ry")
(use "RealEqSIntro")
(assume "n")
(ng #t)
(use "RatEqvSym")
(use "RatEqvTimesPlusMinus")
(assume "EqSHyp" "x" "y" "Rx" "Ry")
(use "RealEqSToEq")
(autoreal)
(use "EqSHyp")
(use "Rx")
(use "Ry")
(check-and-save "RealSqDiffFactor")

;; Interval bound on constructive reals: a0 <<= x <<= b0 -> |x| <<= max(|a0|, |b0|)
(set-goal "all a0,b0,x(a0<<=x -> x<<=b0 -> abs x<<=(abs a0 max abs b0))")
(assume "a0" "b0" "x" "a0<=x" "x<=b0")
(use "RealLeAbs")
;; x <<= abs a0 max abs b0
(use "RealLeTrans" (pt "RealConstr([n]b0)([p]Zero)"))
(use "x<=b0")
(use "RatLeToRealLe")
(use "RatLeTrans" (pt "abs b0"))
(use "Truth")
(use "RatMaxUB2")
;; ~x <<= abs a0 max abs b0
(use "RealLeTrans" (pt "~(RealConstr([n]a0)([p]Zero))"))
(use "RealLeUMinus")
(use "a0<=x")
(ng #t)
(use "RatLeToRealLe")
(use "RatLeTrans" (pt "abs a0"))
(use "RatUMinusLeAbs")
(use "RatMaxUB1")
(check-and-save "RealIntervalAbsBound")

;; Main Theorem (BishopContSqReal):
;; In the sense of Bishop, f(x) = x^2 is continuous on R:
;; For every compact subinterval [a0, b0], there exists an explicit modulus
;; of continuity om : pos => pos such that for all p and all constructive
;; reals x, y in [a0, b0]:
;;   |x - y| <<= 1 / 2^(om p)  -->  |x^2 - y^2| <<= 1 / 2^p.
(set-goal
 "all a0,b0 exl om all p,x,y(
   Real x -> Real y ->
   a0<<=x -> x<<=b0 ->
   a0<<=y -> y<<=b0 ->
   abs(x+ ~y)<<=(1#2**om p) ->
   abs(x*x+ ~(y*y))<<=(1#2**p))")
(assume "a0" "b0")
(intro 0 (pt "[p]p+SqBoundPos a0 b0"))
(assume "p" "x" "y" "Rx" "Ry" "a0<=x" "x<=b0" "a0<=y" "y<=b0" "|x-y|Bd")
(ng #t)
(simpreal "RealSqDiffFactor")
(simpreal "RealAbsTimes")
(use "RealLeTrans"
     (pt "RealConstr([n](2**(SqBoundPos a0 b0)#1))([p0]Zero)*
          RealConstr([n](1#2**(p+SqBoundPos a0 b0)))([p0]Zero)"))
(use "RealLeMonTimesTwo")
(use "RealLeZeroAbs")
(autoreal)
(use "RealLeZeroAbs")
(autoreal)
;; Bound |x + y| <<= 2**(SqBoundPos a0 b0)
(use "RealLeTrans" (pt "abs x+abs y"))
(use "RealLeAbsPlus")
(use "Rx")
(use "Ry")
(use "RealLeTrans"
     (pt "RealConstr([n](abs a0 max abs b0))([p0]Zero)+
          RealConstr([n](abs a0 max abs b0))([p0]Zero)"))
(use "RealLeMonPlusTwo")
(use "RealIntervalAbsBound")
(use "a0<=x")
(use "x<=b0")
(use "RealIntervalAbsBound")
(use "a0<=y")
(use "y<=b0")
(ng #t)
(use "RatLeToRealLe")
(use "SqBoundPosProp")
;; Bound |x - y| <<= 1 / 2**(p + SqBoundPos a0 b0)
(use "|x-y|Bd")
;; Cancel powers of two: 2**q * (1 / 2**(p + q)) <= 1 / 2**p
(ng #t)
(use "RatLeToRealLe")
(use "RatPowCancelMod")
(autoreal)
(check-and-save "BishopContSqReal")
(set! COMMENT-FLAG #t)

(display "=== Extracted constructive modulus program (BishopContSqReal) ===")
(newline)
(define et (proof-to-extracted-term (theorem-name-to-proof "BishopContSqReal")))
(pp (rename-variables et))
(newline)
(add-sound "BishopContSqReal")
(cdp "BishopContSqRealSound")
(display "=== Sample modulus evaluations (a0, b0, p) -> om(p) ===")
(newline)
(display "Interval [-1, 1], p = 10 -> om(10) = ")
(pp (nt (mk-term-in-app-form et (pt "IntN 1#1") (pt "1#1") (pt "10"))))
(display "Interval [-10, 10], p = 10 -> om(10) = ")
(pp (nt (mk-term-in-app-form et (pt "IntN 10#1") (pt "10#1") (pt "10"))))
(exit)
