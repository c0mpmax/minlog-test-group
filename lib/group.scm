;; group.scm
;; Constructive Bishop-Setoid Group Theory in Minlog.
;;
;; Prerequisites: (libload "nat.scm")
;;
;; Design:
;; Following constructive mathematics (E. Bishop) and Minlog's polymorphic
;; higher-order architecture, a group on an arbitrary representation type `alpha`
;; is specified relative to:
;;   - a carrier predicate `G^` of arity `(alpha)` (membership in the group),
;;   - an equivalence relation `EqG^` of arity `(alpha, alpha)` (Bishop setoid
;;     equality on `G^`),
;;   - binary operation `op^ : alpha => alpha => alpha`,
;;   - neutral element `e^ : alpha`,
;;   - inverse operation `inv^ : alpha => alpha`.
;;
;; Only the minimal left axioms (left unit `e * x == x` and left inverse
;; `(inv x) * x == e`) are required in `GroupIntro`. All right-handed laws,
;; cancellation laws, uniqueness of unit/inverse, involution, anti-homomorphism
;; of inverse `(x * y)^(-1) == y^(-1) * x^(-1)`, unique solvability of equations,
;; exponentiation laws `x^(m+n) == x^m * x^n`, abelian groups, subgroups, the
;; one-step subgroup criterion, group homomorphisms, and the kernel subgroup
;; theorem are formally derived without any global assumptions.

(if (not (assoc "nat" ALGEBRAS))
    (myerror "First execute (libload \"nat.scm\")"))

(display "loading group.scm ...") (newline)

(define GROUP-OLD-COMMENT-FLAG COMMENT-FLAG)
(set! COMMENT-FLAG #f)

;; ============================================================================
;; 1. Variables and Core Inductive Definition of `Group`
;; ============================================================================

(add-var-name "gx" "gy" "gz" "gw" (py "alpha"))
(add-var-name "gop" (py "alpha=>alpha=>alpha"))
(add-var-name "ge" (py "alpha"))
(add-var-name "ginv" (py "alpha=>alpha"))
(add-pvar-name "G" (make-arity (py "alpha")))
(add-pvar-name "EqG" (make-arity (py "alpha") (py "alpha")))

(add-ids
 (list (list "Group"
             (make-arity (py "alpha=>alpha=>alpha")
                         (py "alpha")
                         (py "alpha=>alpha"))))
 '("allnc gop^,ge^,ginv^(
     G^ ge^ ->
     allnc gx^,gy^(G^ gx^ -> G^ gy^ -> G^(gop^ gx^ gy^)) ->
     allnc gx^(G^ gx^ -> G^(ginv^ gx^)) ->
     allnc gx^(G^ gx^ -> EqG^ gx^ gx^) ->
     allnc gx^,gy^(EqG^ gx^ gy^ -> EqG^ gy^ gx^) ->
     allnc gx^,gy^,gz^(EqG^ gx^ gy^ -> EqG^ gy^ gz^ -> EqG^ gx^ gz^) ->
     allnc gx^1,gx^2,gy^1,gy^2(
       EqG^ gx^1 gx^2 -> EqG^ gy^1 gy^2 ->
       EqG^(gop^ gx^1 gy^1)(gop^ gx^2 gy^2)) ->
     allnc gx^1,gx^2(EqG^ gx^1 gx^2 -> EqG^(ginv^ gx^1)(ginv^ gx^2)) ->
     allnc gx^,gy^,gz^(
       G^ gx^ -> G^ gy^ -> G^ gz^ ->
       EqG^(gop^(gop^ gx^ gy^)gz^)(gop^ gx^(gop^ gy^ gz^))) ->
     allnc gx^(G^ gx^ -> EqG^(gop^ ge^ gx^)gx^) ->
     allnc gx^(G^ gx^ -> EqG^(gop^(ginv^ gx^)gx^)ge^) ->
     Group gop^ ge^ ginv^)" "GroupIntro"))

;; ============================================================================
;; 2. Elimination Projections of `Group`
;; ============================================================================

;; GroupUnitElem
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ ge^)")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupUnitElem")

;; GroupOpClosed
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^,gy^(G^ gx^ -> G^ gy^ -> G^(gop^ gx^ gy^)))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupOpClosed")

;; GroupInvClosed
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^(G^ gx^ -> G^(ginv^ gx^)))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupInvClosed")

;; GroupEqRefl
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^(G^ gx^ -> EqG^ gx^ gx^))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupEqRefl")

;; GroupEqSym
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^,gy^(EqG^ gx^ gy^ -> EqG^ gy^ gx^))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupEqSym")

;; GroupEqTrans
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^,gy^,gz^(EqG^ gx^ gy^ -> EqG^ gy^ gz^ -> EqG^ gx^ gz^))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupEqTrans")

;; GroupOpCompat
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^1,gx^2,gy^1,gy^2(
     EqG^ gx^1 gx^2 -> EqG^ gy^1 gy^2 ->
     EqG^(gop^ gx^1 gy^1)(gop^ gx^2 gy^2)))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupOpCompat")

;; GroupInvCompat
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^1,gx^2(EqG^ gx^1 gx^2 -> EqG^(ginv^ gx^1)(ginv^ gx^2)))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupInvCompat")

;; GroupAssoc
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^,gy^,gz^(
     G^ gx^ -> G^ gy^ -> G^ gz^ ->
     EqG^(gop^(gop^ gx^ gy^)gz^)(gop^ gx^(gop^ gy^ gz^))))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupAssoc")

;; GroupUnitLeft
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^(G^ gx^ -> EqG^(gop^ ge^ gx^)gx^))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupUnitLeft")

;; GroupInvLeft
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^(G^ gx^ -> EqG^(gop^(ginv^ gx^)gx^)ge^))")
(assume "gop^" "ge^" "ginv^" "Grp")
(elim "Grp")
(search)
(save "GroupInvLeft")

;; One-sided congruence helpers
;; GroupOpCompatL: x1 == x2 -> x1 * z == x2 * z
(set-goal
 "allnc gop^,ge^,ginv^,gx^1,gx^2,gz^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gz^ -> EqG^ gx^1 gx^2 -> EqG^(gop^ gx^1 gz^)(gop^ gx^2 gz^))")
(assume "gop^" "ge^" "ginv^" "gx^1" "gx^2" "gz^" "Grp" "Gz" "Eqx")
(use "GroupOpCompat" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Eqx")
(use "GroupEqRefl" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gz")
(save "GroupOpCompatL")

;; GroupOpCompatR: y1 == y2 -> z * y1 == z * y2
(set-goal
 "allnc gop^,ge^,ginv^,gz^,gy^1,gy^2(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gz^ -> EqG^ gy^1 gy^2 -> EqG^(gop^ gz^ gy^1)(gop^ gz^ gy^2))")
(assume "gop^" "ge^" "ginv^" "gz^" "gy^1" "gy^2" "Grp" "Gz" "Eqy")
(use "GroupOpCompat" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupEqRefl" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gz")
(use "Eqy")
(save "GroupOpCompatR")

;; ============================================================================
;; 3. Core Derived Group Theorems (from Left Axioms Alone)
;; ============================================================================

;; GroupIdempToUnit: x * x == x -> x == e
(set-goal
 "allnc gop^,ge^,ginv^,gx^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> EqG^(gop^ gx^ gx^)gx^ -> EqG^ gx^ ge^)")
(assume "gop^" "ge^" "ginv^" "gx^" "Grp" "Gx" "Idemp")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gop^ ge^ gx^"))
(use "Grp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupUnitLeft" (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(gop^(ginv^ gx^)gx^)gx^"))
(use "Grp")
(use "GroupOpCompatL" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvLeft")
(use "Grp")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(ginv^ gx^)(gop^ gx^ gx^)"))
(use "Grp")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gx")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(ginv^ gx^)gx^"))
(use "Grp")
(use "GroupOpCompatR" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Idemp")
(use "GroupInvLeft")
(use "Grp")
(use "Gx")
(save "GroupIdempToUnit")

;; GroupInvRight: x * (inv x) == e
(set-goal
 "allnc gop^,ge^,ginv^,gx^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> EqG^(gop^ gx^(ginv^ gx^))ge^)")
(assume "gop^" "ge^" "ginv^" "gx^" "Grp" "Gx")
(assert "G^(ginv^ gx^)")
 (use "GroupInvClosed" (pt "gop^") (pt "ge^"))
 (use "Grp")
 (use "Gx")
(assume "Ginvx")
(assert "G^(gop^ gx^(ginv^ gx^))")
 (use "GroupOpClosed" (pt "ge^") (pt "ginv^"))
 (use "Grp")
 (use "Gx")
 (use "Ginvx")
(assume "Gu")
(use "GroupIdempToUnit" (pt "gop^") (pt "ginv^"))
(use "Grp")
(use "Gu")
;; Show (x * inv x) * (x * inv x) == x * inv x
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ gx^(gop^(ginv^ gx^)(gop^ gx^(ginv^ gx^)))"))
(use "Grp")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "Ginvx")
(use "Gu")
(use "GroupOpCompatR" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(gop^(ginv^ gx^)gx^)(ginv^ gx^)"))
(use "Grp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Ginvx")
(use "Gx")
(use "Ginvx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ ge^(ginv^ gx^)"))
(use "Grp")
(use "GroupOpCompatL" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Ginvx")
(use "GroupInvLeft")
(use "Grp")
(use "Gx")
(use "GroupUnitLeft" (pt "ginv^"))
(use "Grp")
(use "Ginvx")
(save "GroupInvRight")

;; GroupUnitRight: x * e == x
(set-goal
 "allnc gop^,ge^,ginv^,gx^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> EqG^(gop^ gx^ ge^)gx^)")
(assume "gop^" "ge^" "ginv^" "gx^" "Grp" "Gx")
(assert "G^(ginv^ gx^)")
 (use "GroupInvClosed" (pt "gop^") (pt "ge^"))
 (use "Grp")
 (use "Gx")
(assume "Ginvx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ gx^(gop^(ginv^ gx^)gx^)"))
(use "Grp")
(use "GroupOpCompatR" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvLeft")
(use "Grp")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(gop^ gx^(ginv^ gx^))gx^"))
(use "Grp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "Ginvx")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ ge^ gx^"))
(use "Grp")
(use "GroupOpCompatL" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "GroupInvRight")
(use "Grp")
(use "Gx")
(use "GroupUnitLeft" (pt "ginv^"))
(use "Grp")
(use "Gx")
(save "GroupUnitRight")

;; Helper: (inv x) * (x * y) == y
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ -> EqG^(gop^(ginv^ gx^)(gop^ gx^ gy^))gy^)")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "Grp" "Gx" "Gy")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(gop^(ginv^ gx^)gx^)gy^"))
(use "Grp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gx")
(use "Gy")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ ge^ gy^"))
(use "Grp")
(use "GroupOpCompatL" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gy")
(use "GroupInvLeft")
(use "Grp")
(use "Gx")
(use "GroupUnitLeft" (pt "ginv^"))
(use "Grp")
(use "Gy")
(save "GroupInvMulLeft")

;; Helper: x * ((inv x) * y) == y
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ -> EqG^(gop^ gx^(gop^(ginv^ gx^)gy^))gy^)")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "Grp" "Gx" "Gy")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(gop^ gx^(ginv^ gx^))gy^"))
(use "Grp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gy")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ ge^ gy^"))
(use "Grp")
(use "GroupOpCompatL" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gy")
(use "GroupInvRight")
(use "Grp")
(use "Gx")
(use "GroupUnitLeft" (pt "ginv^"))
(use "Grp")
(use "Gy")
(save "GroupMulInvLeft")

;; Helper: (y * x) * (inv x) == y
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ -> EqG^(gop^(gop^ gy^ gx^)(ginv^ gx^))gy^)")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "Grp" "Gx" "Gy")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ gy^(gop^ gx^(ginv^ gx^))"))
(use "Grp")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gy")
(use "Gx")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ gy^ ge^"))
(use "Grp")
(use "GroupOpCompatR" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gy")
(use "GroupInvRight")
(use "Grp")
(use "Gx")
(use "GroupUnitRight" (pt "ginv^"))
(use "Grp")
(use "Gy")
(save "GroupMulInvRight")

;; Helper: (y * (inv x)) * x == y
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ -> EqG^(gop^(gop^ gy^(ginv^ gx^))gx^)gy^)")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "Grp" "Gx" "Gy")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ gy^(gop^(ginv^ gx^)gx^)"))
(use "Grp")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gy")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^ gy^ ge^"))
(use "Grp")
(use "GroupOpCompatR" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gy")
(use "GroupInvLeft")
(use "Grp")
(use "Gx")
(use "GroupUnitRight" (pt "ginv^"))
(use "Grp")
(use "Gy")
(save "GroupInvMulRight")

;; GroupCancelLeft: x * y == x * z -> y == z
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^,gz^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ -> G^ gz^ ->
   EqG^(gop^ gx^ gy^)(gop^ gx^ gz^) -> EqG^ gy^ gz^)")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "gz^" "Grp" "Gx" "Gy" "Gz" "EqHyp")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(ginv^ gx^)(gop^ gx^ gy^)"))
(use "Grp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvMulLeft" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gy")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(ginv^ gx^)(gop^ gx^ gz^)"))
(use "Grp")
(use "GroupOpCompatR" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "EqHyp")
(use "GroupInvMulLeft" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gz")
(save "GroupCancelLeft")

;; GroupCancelRight: y * x == z * x -> y == z
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^,gz^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ -> G^ gz^ ->
   EqG^(gop^ gy^ gx^)(gop^ gz^ gx^) -> EqG^ gy^ gz^)")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "gz^" "Grp" "Gx" "Gy" "Gz" "EqHyp")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(gop^ gy^ gx^)(ginv^ gx^)"))
(use "Grp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupMulInvRight" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gy")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(gop^ gz^ gx^)(ginv^ gx^)"))
(use "Grp")
(use "GroupOpCompatL" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "EqHyp")
(use "GroupMulInvRight" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gz")
(save "GroupCancelRight")

;; GroupUnitUnique: if e' * x == x for some x in G, then e' == e
(set-goal
 "allnc gop^,ge^,ginv^,ge^1,gx^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ ge^1 -> G^ gx^ -> EqG^(gop^ ge^1 gx^)gx^ -> EqG^ ge^1 ge^)")
(assume "gop^" "ge^" "ginv^" "ge^1" "gx^" "Grp" "Ge1" "Gx" "EqHyp")
(use "GroupCancelRight" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gx^"))
(use "Grp")
(use "Gx")
(use "Ge1")
(use "GroupUnitElem" (pt "gop^") (pt "ginv^"))
(use "Grp")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gx^"))
(use "Grp")
(use "EqHyp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupUnitLeft" (pt "ginv^"))
(use "Grp")
(use "Gx")
(save "GroupUnitUnique")

;; GroupInvUniqueLeft: y * x == e -> y == inv x
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ -> EqG^(gop^ gy^ gx^)ge^ -> EqG^ gy^(ginv^ gx^))")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "Grp" "Gx" "Gy" "EqHyp")
(use "GroupCancelRight" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gx^"))
(use "Grp")
(use "Gx")
(use "Gy")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "ge^"))
(use "Grp")
(use "EqHyp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvLeft")
(use "Grp")
(use "Gx")
(save "GroupInvUniqueLeft")

;; GroupInvUniqueRight: x * y == e -> y == inv x
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ -> EqG^(gop^ gx^ gy^)ge^ -> EqG^ gy^(ginv^ gx^))")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "Grp" "Gx" "Gy" "EqHyp")
(use "GroupCancelLeft" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gx^"))
(use "Grp")
(use "Gx")
(use "Gy")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "ge^"))
(use "Grp")
(use "EqHyp")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvRight")
(use "Grp")
(use "Gx")
(save "GroupInvUniqueRight")

;; GroupInvInv: inv (inv x) == x
(set-goal
 "allnc gop^,ge^,ginv^,gx^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> EqG^(ginv^(ginv^ gx^))gx^)")
(assume "gop^" "ge^" "ginv^" "gx^" "Grp" "Gx")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvUniqueLeft" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gx")
(use "GroupInvRight")
(use "Grp")
(use "Gx")
(save "GroupInvInv")

;; GroupInvUnit: inv e == e
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   EqG^(ginv^ ge^)ge^)")
(assume "gop^" "ge^" "ginv^" "Grp")
(assert "G^ ge^")
 (use "GroupUnitElem" (pt "gop^") (pt "ginv^"))
 (use "Grp")
(assume "Ge")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvUniqueLeft" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Ge")
(use "Ge")
(use "GroupUnitLeft" (pt "ginv^"))
(use "Grp")
(use "Ge")
(save "GroupInvUnit")

;; GroupInvOp (Shoe-Sock Theorem): inv (x * y) == (inv y) * (inv x)
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ ->
   EqG^(ginv^(gop^ gx^ gy^))(gop^(ginv^ gy^)(ginv^ gx^)))")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "Grp" "Gx" "Gy")
(assert "G^(ginv^ gx^)")
 (use "GroupInvClosed" (pt "gop^") (pt "ge^"))
 (use "Grp")
 (use "Gx")
(assume "Ginvx")
(assert "G^(ginv^ gy^)")
 (use "GroupInvClosed" (pt "gop^") (pt "ge^"))
 (use "Grp")
 (use "Gy")
(assume "Ginvy")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvUniqueLeft" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "GroupOpClosed" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "Gy")
(use "GroupOpClosed" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Ginvy")
(use "Ginvx")
;; Show ((inv y * inv x) * (x * y)) == e
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(ginv^ gy^)(gop^(ginv^ gx^)(gop^ gx^ gy^))"))
(use "Grp")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Ginvy")
(use "Ginvx")
(use "GroupOpClosed" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "Gy")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(ginv^ gy^)gy^"))
(use "Grp")
(use "GroupOpCompatR" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Ginvy")
(use "GroupInvMulLeft" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gy")
(use "GroupInvLeft")
(use "Grp")
(use "Gy")
(save "GroupInvOp")

;; Witness-carrying constructive existential `GrpEx` for general type `alpha`
;; (generates algebra `algGrpEx alpha` with constructor `CGrpExIntro : alpha => algGrpEx alpha`).
(add-ids (list (list "GrpEx" (make-arity) "algGrpEx"))
         '("all gx^(G^ gx^ -> GrpEx)" "GrpExIntro"))

;; GroupSolveLeft: Constructive unique solvability of x * z == y
;; Extracts polymorphic solver: [gop, ginv, gx, gy] CGrpExIntro (gop (ginv gx) gy)
(set-goal
 "all gop^,ginv^,gx^,gy^ allnc ge^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ ->
   (GrpEx alpha (cterm (gz^)
     G^ gz^ andnc EqG^(gop^ gx^ gz^)gy^ andnc
     allnc gw^(G^ gw^ -> EqG^(gop^ gx^ gw^)gy^ -> EqG^ gw^ gz^))))")
(assume "gop^" "ginv^" "gx^" "gy^" "ge^" "Grp" "Gx" "Gy")
(intro 0 (pt "gop^(ginv^ gx^)gy^"))
(assert "G^(gop^(ginv^ gx^)gy^)")
 (use "GroupOpClosed" (pt "ge^") (pt "ginv^"))
 (use "Grp")
 (use "GroupInvClosed" (pt "gop^") (pt "ge^"))
 (use "Grp")
 (use "Gx")
 (use "Gy")
(assume "Gsol")
(split)
(use "Gsol")
(split)
(use "GroupMulInvLeft" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gy")
(assume "gw^" "Gw" "Eqw")
(use "GroupCancelLeft" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gx^"))
(use "Grp")
(use "Gx")
(use "Gw")
(use "Gsol")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gy^"))
(use "Grp")
(use "Eqw")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupMulInvLeft" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gy")
(save "GroupSolveLeft")

;; GroupSolveRight: Constructive unique solvability of z * x == y
;; Extracts polymorphic solver: [gop, ginv, gx, gy] CGrpExIntro (gop gy (ginv gx))
(set-goal
 "all gop^,ginv^,gx^,gy^ allnc ge^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ ->
   (GrpEx alpha (cterm (gz^)
     G^ gz^ andnc EqG^(gop^ gz^ gx^)gy^ andnc
     allnc gw^(G^ gw^ -> EqG^(gop^ gw^ gx^)gy^ -> EqG^ gw^ gz^))))")
(assume "gop^" "ginv^" "gx^" "gy^" "ge^" "Grp" "Gx" "Gy")
(intro 0 (pt "gop^ gy^(ginv^ gx^)"))
(assert "G^(gop^ gy^(ginv^ gx^))")
 (use "GroupOpClosed" (pt "ge^") (pt "ginv^"))
 (use "Grp")
 (use "Gy")
 (use "GroupInvClosed" (pt "gop^") (pt "ge^"))
 (use "Grp")
 (use "Gx")
(assume "Gsol")
(split)
(use "Gsol")
(split)
(use "GroupInvMulRight" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gy")
(assume "gw^" "Gw" "Eqw")
(use "GroupCancelRight" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gx^"))
(use "Grp")
(use "Gx")
(use "Gw")
(use "Gsol")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gy^"))
(use "Grp")
(use "Eqw")
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupInvMulRight" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gy")
(save "GroupSolveRight")

;; ============================================================================
;; 4. Natural-Number Powers `GrpPow` (x^0 = e, x^(n+1) = x^n * x)
;; ============================================================================

(add-program-constant
 "GrpPow" (py "(alpha=>alpha=>alpha)=>alpha=>alpha=>nat=>alpha") t-deg-zero)
(add-computation-rules
 "(GrpPow alpha)gop^ ge^ gx^ Zero" "ge^"
 "(GrpPow alpha)gop^ ge^ gx^(Succ n)" "gop^((GrpPow alpha)gop^ ge^ gx^ n)gx^")

;; GroupPowClosed: x in G -> x^n in G
(set-goal
 "allnc gop^,ge^,ginv^,gx^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> all n G^((GrpPow alpha)gop^ ge^ gx^ n))")
(assume "gop^" "ge^" "ginv^" "gx^" "Grp" "Gx")
(ind)
(ng #t)
(use "GroupUnitElem" (pt "gop^") (pt "ginv^"))
(use "Grp")
(assume "n" "IH")
(ng #t)
(use "GroupOpClosed" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "IH")
(use "Gx")
(save "GroupPowClosed")

;; GroupPowUnit: e^n == e
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   all n EqG^((GrpPow alpha)gop^ ge^ ge^ n)ge^)")
(assume "gop^" "ge^" "ginv^" "Grp")
(assert "G^ ge^")
 (use "GroupUnitElem" (pt "gop^") (pt "ginv^"))
 (use "Grp")
(assume "Ge")
(ind)
(ng #t)
(use "GroupEqRefl" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Ge")
(assume "n" "IH")
(ng #t)
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^") (pt "gop^ ge^ ge^"))
(use "Grp")
(use "GroupOpCompatL" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Ge")
(use "IH")
(use "GroupUnitLeft" (pt "ginv^"))
(use "Grp")
(use "Ge")
(save "GroupPowUnit")

;; GroupPowPlus: x^(m + n) == x^m * x^n
(set-goal
 "allnc gop^,ge^,ginv^,gx^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ ->
   all m,n EqG^((GrpPow alpha)gop^ ge^ gx^(m+n))
               (gop^((GrpPow alpha)gop^ ge^ gx^ m)
                    ((GrpPow alpha)gop^ ge^ gx^ n)))")
(assume "gop^" "ge^" "ginv^" "gx^" "Grp" "Gx" "m")
(ind)
;; Base case n = 0: x^m == x^m * e
(ng #t)
(use "GroupEqSym" (pt "gop^") (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupUnitRight" (pt "ginv^"))
(use "Grp")
(use "GroupPowClosed" (pt "ginv^"))
(use "Grp")
(use "Gx")
;; Step case n -> Succ n: (x^(m+n)) * x == x^m * (x^n * x)
(assume "n" "IH")
(ng #t)
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(gop^((GrpPow alpha)gop^ ge^ gx^ m)((GrpPow alpha)gop^ ge^ gx^ n))gx^"))
(use "Grp")
(use "GroupOpCompatL" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "IH")
(use "GroupAssoc" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "GroupPowClosed" (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "GroupPowClosed" (pt "ginv^"))
(use "Grp")
(use "Gx")
(use "Gx")
(save "GroupPowPlus")

;; ============================================================================
;; 5. Abelian Groups (`AbelianGroup`)
;; ============================================================================

(add-ids
 (list (list "AbelianGroup"
             (make-arity (py "alpha=>alpha=>alpha")
                         (py "alpha")
                         (py "alpha=>alpha"))))
 '("allnc gop^,ge^,ginv^(
     (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
     allnc gx^,gy^(G^ gx^ -> G^ gy^ -> EqG^(gop^ gx^ gy^)(gop^ gy^ gx^)) ->
     AbelianGroup gop^ ge^ ginv^)" "AbelianGroupIntro"))

;; AbelianGroupToGroup
(set-goal
 "allnc gop^,ge^,ginv^(
   (AbelianGroup (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^)")
(assume "gop^" "ge^" "ginv^" "AbGrp")
(elim "AbGrp")
(search)
(save "AbelianGroupToGroup")

;; AbelianGroupComm
(set-goal
 "allnc gop^,ge^,ginv^(
   (AbelianGroup (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^,gy^(G^ gx^ -> G^ gy^ -> EqG^(gop^ gx^ gy^)(gop^ gy^ gx^)))")
(assume "gop^" "ge^" "ginv^" "AbGrp")
(elim "AbGrp")
(search)
(save "AbelianGroupComm")

;; AbelianGroupInvOp: in an Abelian group, inv (x * y) == (inv x) * (inv y)
(set-goal
 "allnc gop^,ge^,ginv^,gx^,gy^(
   (AbelianGroup (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   G^ gx^ -> G^ gy^ ->
   EqG^(ginv^(gop^ gx^ gy^))(gop^(ginv^ gx^)(ginv^ gy^)))")
(assume "gop^" "ge^" "ginv^" "gx^" "gy^" "AbGrp" "Gx" "Gy")
(assert "(Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^")
 (use "AbelianGroupToGroup")
 (use "AbGrp")
(assume "Grp")
(use "GroupEqTrans" (pt "gop^") (pt "ge^") (pt "ginv^")
     (pt "gop^(ginv^ gy^)(ginv^ gx^)"))
(use "Grp")
(use "GroupInvOp" (pt "ge^"))
(use "Grp")
(use "Gx")
(use "Gy")
(use "AbelianGroupComm" (pt "ge^") (pt "ginv^"))
(use "AbGrp")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gy")
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "Gx")
(save "AbelianGroupInvOp")

;; ============================================================================
;; 6. Subgroups (`Subgroup`) and the One-Step Subgroup Criterion
;; ============================================================================

(add-pvar-name "GSub" (make-arity (py "alpha")))

(add-ids
 (list (list "Subgroup"
             (make-arity (py "alpha=>alpha=>alpha")
                         (py "alpha")
                         (py "alpha=>alpha"))))
 '("allnc gop^,ge^,ginv^(
     (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
     allnc gx^(GSub^ gx^ -> G^ gx^) ->
     GSub^ ge^ ->
     allnc gx^,gy^(GSub^ gx^ -> GSub^ gy^ -> GSub^(gop^ gx^ gy^)) ->
     allnc gx^(GSub^ gx^ -> GSub^(ginv^ gx^)) ->
     Subgroup gop^ ge^ ginv^)" "SubgroupIntro"))

;; SubgroupIsGroup: Every subgroup (GSub, EqG) of G is itself a Group!
(set-goal
 "allnc gop^,ge^,ginv^(
   (Subgroup (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^) (cterm (gx^) GSub^ gx^))
   gop^ ge^ ginv^ ->
   (Group (cterm (gx^) GSub^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^)")
(assume "gop^" "ge^" "ginv^" "SubHyp")
(elim "SubHyp")
(assume "gop^1" "ge^1" "ginv^1" "Grp" "HsubG" "He" "Hop" "Hinv")
(intro 0)
(use "He")
(use "Hop")
(use "Hinv")
(assume "gx^" "Hx")
(use "GroupEqRefl" (pt "gop^1") (pt "ge^1") (pt "ginv^1"))
(use "Grp")
(use "HsubG")
(use "Hx")
(use "GroupEqSym" (pt "gop^1") (pt "ge^1") (pt "ginv^1"))
(use "Grp")
(use "GroupEqTrans" (pt "gop^1") (pt "ge^1") (pt "ginv^1"))
(use "Grp")
(use "GroupOpCompat" (pt "ge^1") (pt "ginv^1"))
(use "Grp")
(use "GroupInvCompat" (pt "gop^1") (pt "ge^1"))
(use "Grp")
(assume "gx^" "gy^" "gz^" "Hx" "Hy" "Hz")
(use "GroupAssoc" (pt "ge^1") (pt "ginv^1"))
(use "Grp")
(use "HsubG")
(use "Hx")
(use "HsubG")
(use "Hy")
(use "HsubG")
(use "Hz")
(assume "gx^" "Hx")
(use "GroupUnitLeft" (pt "ginv^1"))
(use "Grp")
(use "HsubG")
(use "Hx")
(assume "gx^" "Hx")
(use "GroupInvLeft")
(use "Grp")
(use "HsubG")
(use "Hx")
(save "SubgroupIsGroup")

;; SubgroupCrit: Classic one-step subgroup criterion:
;; If H <= G respects EqG, contains e, and is closed under (x, y) |-> x * inv y,
;; then H is a Subgroup of G.
(set-goal
 "allnc gop^,ge^,ginv^(
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
   allnc gx^(GSub^ gx^ -> G^ gx^) ->
   allnc gx^,gy^(EqG^ gx^ gy^ -> GSub^ gx^ -> GSub^ gy^) ->
   GSub^ ge^ ->
   allnc gx^,gy^(GSub^ gx^ -> GSub^ gy^ -> GSub^(gop^ gx^(ginv^ gy^))) ->
   (Subgroup (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^) (cterm (gx^) GSub^ gx^))
   gop^ ge^ ginv^)")
(assume "gop^" "ge^" "ginv^" "Grp" "HsubG" "Hcompat" "He" "Hstep")
(assert "allnc gy^(GSub^ gy^ -> GSub^(ginv^ gy^))")
 (assume "gy^" "Hy")
 (use "Hcompat" (pt "gop^ ge^(ginv^ gy^)"))
 (use "GroupUnitLeft" (pt "ginv^"))
 (use "Grp")
 (use "GroupInvClosed" (pt "gop^") (pt "ge^"))
 (use "Grp")
 (use "HsubG")
 (use "Hy")
 (use "Hstep")
 (use "He")
 (use "Hy")
(assume "Hinv")
(intro 0)
(use "Grp")
(use "HsubG")
(use "He")
(assume "gx^" "gy^" "Hx" "Hy")
(use "Hcompat" (pt "gop^ gx^(ginv^(ginv^ gy^))"))
(use "GroupOpCompatR" (pt "ge^") (pt "ginv^"))
(use "Grp")
(use "HsubG")
(use "Hx")
(use "GroupInvInv" (pt "gop^") (pt "ge^"))
(use "Grp")
(use "HsubG")
(use "Hy")
(use "Hstep")
(use "Hx")
(use "Hinv")
(use "Hy")
(use "Hinv")
(save "SubgroupCrit")

;; ============================================================================
;; 7. Group Homomorphisms (`GroupHom`) across Polymorphic Types `alpha => beta`
;;    and the Kernel Subgroup Theorem
;; ============================================================================

(add-var-name "hy" "hz" (py "beta"))
(add-var-name "hop" (py "beta=>beta=>beta"))
(add-var-name "he" (py "beta"))
(add-var-name "hinv" (py "beta=>beta"))
(add-var-name "phi" (py "alpha=>beta"))
(add-pvar-name "GTwo" (make-arity (py "beta")))
(add-pvar-name "EqGTwo" (make-arity (py "beta") (py "beta")))

(add-ids
 (list (list "GroupHom"
             (make-arity (py "alpha=>alpha=>alpha")
                         (py "alpha")
                         (py "alpha=>alpha")
                         (py "beta=>beta=>beta")
                         (py "beta")
                         (py "beta=>beta")
                         (py "alpha=>beta"))))
 '("allnc gop^,ge^,ginv^,hop^,he^,hinv^,phi^(
     (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^ ->
     (Group (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))hop^ he^ hinv^ ->
     allnc gx^(G^ gx^ -> GTwo^(phi^ gx^)) ->
     allnc gx^,gy^(EqG^ gx^ gy^ -> EqGTwo^(phi^ gx^)(phi^ gy^)) ->
     allnc gx^,gy^(G^ gx^ -> G^ gy^ ->
       EqGTwo^(phi^(gop^ gx^ gy^))(hop^(phi^ gx^)(phi^ gy^))) ->
     GroupHom gop^ ge^ ginv^ hop^ he^ hinv^ phi^)" "GroupHomIntro"))

;; Projections for GroupHom
(set-goal
 "allnc gop^,ge^,ginv^,hop^,he^,hinv^,phi^(
   (GroupHom (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)
             (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))
   gop^ ge^ ginv^ hop^ he^ hinv^ phi^ ->
   (Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^))gop^ ge^ ginv^)")
(assume "gop^" "ge^" "ginv^" "hop^" "he^" "hinv^" "phi^" "Hom")
(elim "Hom")
(search)
(save "GroupHomDom")

(set-goal
 "allnc gop^,ge^,ginv^,hop^,he^,hinv^,phi^(
   (GroupHom (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)
             (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))
   gop^ ge^ ginv^ hop^ he^ hinv^ phi^ ->
   (Group (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))hop^ he^ hinv^)")
(assume "gop^" "ge^" "ginv^" "hop^" "he^" "hinv^" "phi^" "Hom")
(elim "Hom")
(search)
(save "GroupHomCod")

(set-goal
 "allnc gop^,ge^,ginv^,hop^,he^,hinv^,phi^(
   (GroupHom (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)
             (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))
   gop^ ge^ ginv^ hop^ he^ hinv^ phi^ ->
   allnc gx^(G^ gx^ -> GTwo^(phi^ gx^)))")
(assume "gop^" "ge^" "ginv^" "hop^" "he^" "hinv^" "phi^" "Hom")
(elim "Hom")
(search)
(save "GroupHomMap")

(set-goal
 "allnc gop^,ge^,ginv^,hop^,he^,hinv^,phi^(
   (GroupHom (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)
             (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))
   gop^ ge^ ginv^ hop^ he^ hinv^ phi^ ->
   allnc gx^,gy^(EqG^ gx^ gy^ -> EqGTwo^(phi^ gx^)(phi^ gy^)))")
(assume "gop^" "ge^" "ginv^" "hop^" "he^" "hinv^" "phi^" "Hom")
(elim "Hom")
(search)
(save "GroupHomCompat")

(set-goal
 "allnc gop^,ge^,ginv^,hop^,he^,hinv^,phi^(
   (GroupHom (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)
             (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))
   gop^ ge^ ginv^ hop^ he^ hinv^ phi^ ->
   allnc gx^,gy^(G^ gx^ -> G^ gy^ ->
     EqGTwo^(phi^(gop^ gx^ gy^))(hop^(phi^ gx^)(phi^ gy^))))")
(assume "gop^" "ge^" "ginv^" "hop^" "he^" "hinv^" "phi^" "Hom")
(elim "Hom")
(search)
(save "GroupHomOp")

;; Helper to instantiate any polymorphic Group theorem from (alpha, G^, EqG^)
;; to any target type `ty`, carrier cterm `g-cterm`, and equality cterm `eq-cterm`
;; via Minlog's `proof-substitute`.
(define (group-subst-thm thm-name ty g-cterm eq-cterm)
  (proof-substitute
   (make-proof-in-aconst-form (theorem-name-to-aconst thm-name))
   (list (list (py "alpha") ty)
         (list (predicate-form-to-predicate (pf "G^ gx^")) g-cterm)
         (list (predicate-form-to-predicate (pf "EqG^ gx^ gy^")) eq-cterm))))

(define (group-beta-thm thm-name)
  (group-subst-thm
   thm-name
   (py "beta")
   (make-cterm (pv "hy^") (pf "GTwo^ hy^"))
   (make-cterm (pv "hy^") (pv "hz^") (pf "EqGTwo^ hy^ hz^"))))

;; GroupHomUnit: phi(e1) ==_2 e2
(set-goal
 "allnc gop^,ge^,ginv^,hop^,he^,hinv^,phi^(
   (GroupHom (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)
             (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))
   gop^ ge^ ginv^ hop^ he^ hinv^ phi^ ->
   EqGTwo^(phi^ ge^)he^)")
(assume "gop^" "ge^" "ginv^" "hop^" "he^" "hinv^" "phi^" "Hom")
(elim "Hom")
(assume "gop^1" "ge^1" "ginv^1" "hop^1" "he^1" "hinv^1" "phi^1"
        "Grp1" "Grp2" "HomMap" "HomCompat" "HomOp")
(assert "G^ ge^1")
 (use "GroupUnitElem" (pt "gop^1") (pt "ginv^1"))
 (use "Grp1")
(assume "Ge1")
(use (group-beta-thm "GroupIdempToUnit") (pt "hop^1") (pt "hinv^1"))
(use "Grp2")
(use "HomMap")
(use "Ge1")
;; Show phi(e1) *_2 phi(e1) ==_2 phi(e1)
(use (group-beta-thm "GroupEqTrans")
     (pt "hop^1") (pt "he^1") (pt "hinv^1") (pt "phi^1(gop^1 ge^1 ge^1)"))
(use "Grp2")
(use (group-beta-thm "GroupEqSym") (pt "hop^1") (pt "he^1") (pt "hinv^1"))
(use "Grp2")
(use "HomOp")
(use "Ge1")
(use "Ge1")
(use "HomCompat")
(use "GroupUnitLeft" (pt "ginv^1"))
(use "Grp1")
(use "Ge1")
(save "GroupHomUnit")

;; GroupHomInv: phi(inv1 x) ==_2 inv2(phi x)
(set-goal
 "allnc gop^,ge^,ginv^,hop^,he^,hinv^,phi^(
   (GroupHom (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)
             (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))
   gop^ ge^ ginv^ hop^ he^ hinv^ phi^ ->
   allnc gx^(G^ gx^ -> EqGTwo^(phi^(ginv^ gx^))(hinv^(phi^ gx^))))")
(assume "gop^" "ge^" "ginv^" "hop^" "he^" "hinv^" "phi^" "Hom" "gx^" "Gx")
(inst-with-to "GroupHomDom"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "Grp1")
(inst-with-to "GroupHomCod"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "Grp2")
(inst-with-to "GroupHomMap"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "HomMap")
(inst-with-to "GroupHomCompat"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "HomCompat")
(inst-with-to "GroupHomOp"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "HomOp")
(inst-with-to "GroupHomUnit"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "PhiUnit")
(assert "G^(ginv^ gx^)")
 (use "GroupInvClosed" (pt "gop^") (pt "ge^"))
 (use "Grp1")
 (use "Gx")
(assume "Ginvx")
(use (group-beta-thm "GroupInvUniqueLeft") (pt "hop^") (pt "he^"))
(use "Grp2")
(use "HomMap")
(use "Gx")
(use "HomMap")
(use "Ginvx")
;; Show phi(inv1 x) *_2 phi(x) ==_2 e2
(use (group-beta-thm "GroupEqTrans")
     (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^(gop^(ginv^ gx^)gx^)"))
(use "Grp2")
(use (group-beta-thm "GroupEqSym") (pt "hop^") (pt "he^") (pt "hinv^"))
(use "Grp2")
(use "HomOp")
(use "Ginvx")
(use "Gx")
(use (group-beta-thm "GroupEqTrans")
     (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^ ge^"))
(use "Grp2")
(use "HomCompat")
(use "GroupInvLeft")
(use "Grp1")
(use "Gx")
(use "PhiUnit")
(save "GroupHomInv")

;; GroupHomKerSubgroup:
;; For any homomorphism phi : G1 -> G2, ker(phi) = {x in G1 | phi(x) ==_2 e2}
;; is a Subgroup of G1 (and therefore itself a Group by SubgroupIsGroup).
(set-goal
 "allnc gop^,ge^,ginv^,hop^,he^,hinv^,phi^(
   (GroupHom (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)
             (cterm (hy^) GTwo^ hy^) (cterm (hy^,hz^) EqGTwo^ hy^ hz^))
   gop^ ge^ ginv^ hop^ he^ hinv^ phi^ ->
   (Subgroup (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)
             (cterm (gx^) G^ gx^ andnc EqGTwo^(phi^ gx^)he^))
   gop^ ge^ ginv^)")
(assume "gop^" "ge^" "ginv^" "hop^" "he^" "hinv^" "phi^" "Hom")
(inst-with-to "GroupHomDom"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "Grp1")
(inst-with-to "GroupHomCod"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "Grp2")
(inst-with-to "GroupHomOp"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "HomOp")
(inst-with-to "GroupHomUnit"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "PhiUnit")
(inst-with-to "GroupHomInv"
 (pt "gop^") (pt "ge^") (pt "ginv^")
 (pt "hop^") (pt "he^") (pt "hinv^") (pt "phi^") "Hom" "PhiInv")
(assert "GTwo^ he^")
 (use (group-beta-thm "GroupUnitElem") (pt "hop^") (pt "hinv^"))
 (use "Grp2")
(assume "Ge2")
(intro 0)
(use "Grp1")
;; (1) ker(phi) <= G1
(assume "gx^" "Kerx")
(use "Kerx")
;; (2) e1 in ker(phi)
(split)
(use "GroupUnitElem" (pt "gop^") (pt "ginv^"))
(use "Grp1")
(use "PhiUnit")
;; (3) ker(phi) closed under op1
(assume "gx^" "gy^" "Kerx" "Kery")
(split)
(use "GroupOpClosed" (pt "ge^") (pt "ginv^"))
(use "Grp1")
(use "Kerx")
(use "Kery")
(use (group-beta-thm "GroupEqTrans")
     (pt "hop^") (pt "he^") (pt "hinv^") (pt "hop^(phi^ gx^)(phi^ gy^)"))
(use "Grp2")
(use "HomOp")
(use "Kerx")
(use "Kery")
(use (group-beta-thm "GroupEqTrans")
     (pt "hop^") (pt "he^") (pt "hinv^") (pt "hop^ he^ he^"))
(use "Grp2")
(use (group-beta-thm "GroupOpCompat") (pt "he^") (pt "hinv^"))
(use "Grp2")
(use "Kerx")
(use "Kery")
(use (group-beta-thm "GroupUnitLeft") (pt "hinv^"))
(use "Grp2")
(use "Ge2")
;; (4) ker(phi) closed under inv1
(assume "gx^" "Kerx")
(split)
(use "GroupInvClosed" (pt "gop^") (pt "ge^"))
(use "Grp1")
(use "Kerx")
(use (group-beta-thm "GroupEqTrans")
     (pt "hop^") (pt "he^") (pt "hinv^") (pt "hinv^(phi^ gx^)"))
(use "Grp2")
(use "PhiInv")
(use "Kerx")
(use (group-beta-thm "GroupEqTrans")
     (pt "hop^") (pt "he^") (pt "hinv^") (pt "hinv^ he^"))
(use "Grp2")
(use (group-beta-thm "GroupInvCompat") (pt "hop^") (pt "he^"))
(use "Grp2")
(use "Kerx")
(use (group-beta-thm "GroupInvUnit") (pt "hop^"))
(use "Grp2")
(save "GroupHomKerSubgroup")

(set! COMMENT-FLAG GROUP-OLD-COMMENT-FLAG)
(display "group.scm loaded successfully.") (newline)
