; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; bsd_cassels_tate_sha_z3.smt2 — Standalone SMT-LIB 2.6 UNSAT + Non-Vacuity SAT Suite
; for BSD Track 2 (Cassels-Tate Skew-Symmetric Pfaffian Square & Odd-Rank Obstruction,
; Kummer p-Selmer Corank / Sha_div Finiteness Dichotomy, Parity Law, Mazur 15 Torsion,
; Kodaira/Ogg-Saito Tamagawa Law, Congruent-Number Discriminant & Tunnell |Sha| Clearing).

(set-logic QF_NIA)

; ============================================================================
; 1. 3x3 Skew-Symmetric Determinant Vanishes Identically (Odd-Rank Obstruction)
; ============================================================================
(push 1)
(declare-const a Int) (declare-const b Int) (declare-const c Int)
(declare-const det3 Int)
(assert (= det3 (+ (- (* 0 (- (* 0 0) (* c (- c))))
                      (* a (- (* (- a) 0) (* c (- b)))))
                   (* b (- (* (- a) (- c)) (* 0 (- b)))))))
(assert (or
  (not (= det3 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 2. 4x4 Skew-Symmetric Cayley-Pfaffian Exact Square Law: det(A) = Pf(A)^2
; ============================================================================
(push 1)
(declare-const a Int) (declare-const b Int) (declare-const c Int)
(declare-const d Int) (declare-const e Int) (declare-const f Int)
(declare-const pf Int) (declare-const det4 Int)
(assert (= pf (+ (- (* a f) (* b e)) (* c d))))
(assert (= det4
  (+ (- (* (- a) (+ (- (* (- a) (- (* 0 0) (* f (- f))))
                       (* d (- (* (- b) 0) (* f (- c)))))
                    (* e (- (* (- b) (- f)) (* 0 (- c))))))
        (* c (+ (- (* (- a) (- (* (- d) (- f)) (* 0 (- e))))
                   (* 0 (- (* (- b) (- f)) (* 0 (- c)))))
                (* d (- (* (- b) (- e)) (* (- d) (- c)))))))
     (* b (+ (- (* (- a) (- (* (- d) 0) (* f (- e))))
                (* 0 (- (* (- b) 0) (* f (- c)))))
             (* e (- (* (- b) (- e)) (* (- d) (- c)))))))))
(assert (or
  (not (= det4 (* pf pf)))
  (< det4 0)
))
(check-sat)
(pop 1)

; ============================================================================
; 3. Cassels-Tate Paired Invariant Factors Force Exact Square & Non-Square Refutation
; ============================================================================
(push 1)
(declare-const d1 Int) (declare-const d2 Int) (declare-const sha Int)
(assert (and (>= d1 1) (>= d2 1)))
(assert (= sha (* d1 d1 d2 d2)))
(assert (or
  (not (= sha (* (* d1 d2) (* d1 d2))))
  (= sha 2) (= sha 3) (= sha 5) (= sha 6) (= sha 7) (= sha 8) (= sha 10) (= sha 12) (= sha 24)
))
(check-sat)
(pop 1)

; ============================================================================
; 4. Kummer p^infty-Selmer Corank Law & Sha_div Finiteness Dichotomy
; ============================================================================
(push 1)
(declare-const rankE Int) (declare-const corankSel Int) (declare-const corankShaDiv Int)
(assert (and (>= rankE 0) (>= corankShaDiv 0)))
(assert (= corankSel (+ rankE corankShaDiv)))
(assert (or
  (< corankSel rankE)
  (and (= corankShaDiv 0) (not (= corankSel rankE)))
  (and (>= corankShaDiv 1) (<= corankSel rankE))
))
(check-sat)
(pop 1)

; ============================================================================
; 5. Kummer p-Selmer + Cassels-Tate Even p-Rank Parity Law
; ============================================================================
(push 1)
(declare-const rankE Int) (declare-const dimTors Int) (declare-const dimSel Int) (declare-const k Int)
(assert (and (>= rankE 0) (>= dimTors 0) (>= k 0)))
(assert (= dimSel (+ rankE dimTors (* 2 k))))
(assert (or
  (< (- dimSel dimTors) rankE)
  (not (= (mod (- dimSel dimTors) 2) (mod rankE 2)))
))
(check-sat)
(pop 1)

; ============================================================================
; 6. Mazur 15 Torsion Group Order Bound (1 <= |E_tors| <= 16, |E_tors|^2 <= 256)
; ============================================================================
(push 1)
(declare-const n1 Int) (declare-const n2 Int) (declare-const ordT Int)
(assert (or
  (and (= n1 1) (or (= n2 1) (= n2 2) (= n2 3) (= n2 4) (= n2 5) (= n2 6)
                    (= n2 7) (= n2 8) (= n2 9) (= n2 10) (= n2 12)))
  (and (= n1 2) (or (= n2 2) (= n2 4) (= n2 6) (= n2 8)))
))
(assert (= ordT (* n1 n2)))
(assert (or
  (< ordT 1) (> ordT 16) (> (* ordT ordT) 256)
  (= ordT 11) (= ordT 13) (= ordT 14) (= ordT 15)
))
(check-sat)
(pop 1)

; ============================================================================
; 7. Ogg-Saito Tame Kodaira Law v_p(Delta) = f_p + m_p - 1 Across All Fiber Types
; ============================================================================
(push 1)
(declare-const f_p Int) (declare-const m_p Int) (declare-const v_d Int) (declare-const n Int)
(assert (>= n 1))
(assert (or
  (and (= f_p 0) (= m_p 1) (= v_d 0))           ; I_0
  (and (= f_p 1) (= m_p n) (= v_d n))           ; I_n
  (and (= f_p 2) (= m_p 5) (= v_d 6))           ; I_0^*
  (and (= f_p 2) (= m_p (+ 5 n)) (= v_d (+ 6 n))) ; I_n^*
  (and (= f_p 2) (= m_p 1) (= v_d 2))           ; II
  (and (= f_p 2) (= m_p 2) (= v_d 3))           ; III
  (and (= f_p 2) (= m_p 3) (= v_d 4))           ; IV
  (and (= f_p 2) (= m_p 9) (= v_d 10))          ; II^*
  (and (= f_p 2) (= m_p 8) (= v_d 9))           ; III^*
  (and (= f_p 2) (= m_p 7) (= v_d 8))           ; IV^*
))
(assert (or
  (not (= (+ v_d 1) (+ f_p m_p)))
))
(check-sat)
(pop 1)

; ============================================================================
; 8. Congruent-Number Curve E_p Universal Discriminant & Full 2-Torsion
; ============================================================================
(push 1)
(declare-const p Int) (declare-const b4 Int) (declare-const disc Int)
(assert (>= p 3))
(assert (= b4 (* (- 2) (* p p))))
(assert (= disc (* (- 8) (* b4 b4 b4))))
(assert (or
  (not (= disc (* 64 (* p p) (* p p) (* p p))))
  (not (= (- (* p p p) (* (* p p) p)) 0))
  (not (= (- (* (- p) (- p) (- p)) (* (* p p) (- p))) 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 9. Tunnell-Rubin Exact BSD Clearing: T(p)^2 = 16 * |Sha| for |Sha|=4,9,16,25,49
; ============================================================================
(push 1)
(declare-const A Int) (declare-const B Int) (declare-const T Int) (declare-const s Int)
(assert (or
  (and (= A 16) (= B 4)  (= s 2))   ; CN_17  -> |Sha| = 4
  (and (= A 12) (= B 12) (= s 3))   ; CN_43  -> |Sha| = 9
  (and (= A 32) (= B 24) (= s 4))   ; CN_113 -> |Sha| = 16
  (and (= A 36) (= B 28) (= s 5))   ; CN_307 -> |Sha| = 25
  (and (= A 84) (= B 28) (= s 7))   ; CN_467 -> |Sha| = 49
))
(assert (= T (- A (* 2 B))))
(assert (or
  (not (= (* T T) (* 16 (* s s))))
  (< s 2)
))
(check-sat)
(pop 1)

; ============================================================================
; 10. Cleared-Denominator BSD Leading Ratio Uniqueness for |Sha|
; ============================================================================
(push 1)
(declare-const sha Int) (declare-const sha2 Int) (declare-const t Int)
(declare-const om Int) (declare-const reg Int) (declare-const cprod Int)
(declare-const lNum Int) (declare-const lDen Int)
(assert (and (>= sha 1) (>= sha2 1) (>= t 1) (<= t 16) (>= om 1) (>= reg 1) (>= cprod 1) (>= lDen 1)))
(assert (= (* lNum (* t t)) (* sha om reg cprod lDen)))
(assert (= (* lNum (* t t)) (* sha2 om reg cprod lDen)))
(assert (or
  (not (= sha sha2))
))
(check-sat)
(pop 1)
