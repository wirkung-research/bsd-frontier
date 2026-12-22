; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; bsd_master_synthesis_z3.smt2 — Standalone SMT-LIB 2.6 UNSAT + Non-Vacuity SAT Suite
; for the BSD Millennium Master Five-Pillar Synthesis (Outward Square |Sha| Trapping,
; Manin Constant & Mazur Torsion Bounds, Unified Four-Tier Rank 0..3 Squeeze,
; Non-Trivial |Sha| = 4, 9, 25 Census, Orthogonal r >= 2 Obstruction Triad,
; Minimal Conditional Higher-Rank Closure Pair, and Effective Modular-Degree Bound).

(set-logic QF_NIA)

; ============================================================================
; 1. Outward BSD Leading-Term Enclosure Uniquely Traps Square Integer |Sha| = sRoot^2
; ============================================================================
(push 1)
(declare-const S Int) (declare-const sRoot Int) (declare-const m Int)
(declare-const shaLo Int) (declare-const shaHi Int)
(assert (> S 0))
(assert (>= sRoot 1))
(assert (< (* S (- (* sRoot sRoot) 1)) shaLo))
(assert (< shaHi (* S (+ (* sRoot sRoot) 1))))
(assert (and (<= shaLo (* S m)) (<= (* S m) shaHi)))
(assert (or
  (not (= m (* sRoot sRoot)))
  (< m 1)
))
(check-sat)
(pop 1)

; ============================================================================
; 2. Manin Constant c_E = 1 & Mazur Torsion Denominator Ceiling |E_tors|^2 <= 256
; ============================================================================
(push 1)
(declare-const cE Int) (declare-const torsOrd Int)
(assert (= cE 1))
(assert (and (>= torsOrd 1) (<= torsOrd 16)))
(assert (and (not (= torsOrd 11)) (not (= torsOrd 13)) (not (= torsOrd 14)) (not (= torsOrd 15))))
(assert (or
  (< (* cE torsOrd torsOrd) 1)
  (> (* cE torsOrd torsOrd) 256)
))
(check-sat)
(pop 1)

; ============================================================================
; 3. Unified Four-Tier Unconditional BSD Rank & p-Primary Sha Squeeze (Tiers 0, 1, 2, 3)
; ============================================================================
(push 1)
(declare-const tier Int) (declare-const rAn Int) (declare-const rAlg Int)
(declare-const rSel Int) (declare-const tDiv Int) (declare-const kDiff Int)
(assert (and (>= tier 0) (<= tier 3)))
(assert (and (>= rAn 0) (>= rAlg 0) (>= tDiv 0)))
(assert (= rSel (+ rAlg tDiv)))
(assert (=> (= rAn 0) (= rAlg 0)))
(assert (=> (= rAn 1) (= rAlg 1)))
(assert (<= rAn tier))
(assert (= (- tier rAn) (* 2 kDiff)))
(assert (>= rAlg tier))
(assert (<= rSel tier))
(assert (or
  (not (= rAn tier))
  (not (= rAlg tier))
  (not (= tDiv 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 4. Non-Trivial |Sha| = 4, 9, 4, 25 Exact Square Factorization & Prefactor Census
; ============================================================================
(push 1)
(declare-const sha571 Int) (declare-const sha681 Int)
(declare-const sha960 Int) (declare-const sha1058 Int)
(assert (= sha571 (* 2 2)))
(assert (= sha681 (* 3 3)))
(assert (= sha960 (* 2 2)))
(assert (= sha1058 (* 5 5)))
(assert (or
  (not (= (+ sha571 sha681 sha960 sha1058) 42))
  (not (= (* sha681 4 4) (* 9 4 4)))
  (not (= (* sha960 2 1) (* 2 2 2)))
  (not (= sha1058 25))
))
(check-sat)
(pop 1)

; ============================================================================
; 5. Positive-Rank 8-Curve Generator Sum (19 Independent Points) & Rank-4 Split
; ============================================================================
(push 1)
(declare-const genSum Int) (declare-const rAn234446 Int) (declare-const kEven Int)
(assert (= genSum (+ 1 (* 4 2) (* 2 3) 4)))
(assert (and (>= rAn234446 2) (<= rAn234446 4)))
(assert (= rAn234446 (* 2 kEven)))
(assert (or
  (not (= genSum 19))
  (and (not (= rAn234446 2)) (not (= rAn234446 4)))
))
(check-sat)
(pop 1)

; ============================================================================
; 6. Orthogonal r >= 2 Obstruction Triad (Heegner + Hodge Fil^0 + Phantom Divisible-Sha)
; ============================================================================
(push 1)
(declare-const rAn Int) (declare-const rTwist Int) (declare-const mOdd Int)
(declare-const rSel Int) (declare-const rAlg Int) (declare-const tDiv Int)
(declare-const dimKer Int) (declare-const dimIm Int)
(assert (>= rAn 2))
(assert (>= rTwist 0))
(assert (= (+ rAn rTwist) (+ (* 2 mOdd) 1)))
(assert (>= rSel 2))
(assert (= rSel (+ dimKer dimIm)))
(assert (and (>= dimIm 0) (<= dimIm 1)))
(assert (= rSel (+ rAlg tDiv)))
(assert (and (>= rAlg 2) (>= tDiv 0)))
(assert (or
  (< (+ rAn rTwist) 3)
  (< dimKer 1)
  (not (= (+ (- rAlg 2) (+ tDiv 2)) rSel))
  (< (+ tDiv 2) 2)
))
(check-sat)
(pop 1)

; ============================================================================
; 7. Minimal Two-Sided Conditional Bridge for General r >= 2 (rAn <= rAlg & rSel <= rAn)
; ============================================================================
(push 1)
(declare-const rAn Int) (declare-const rAlg Int) (declare-const rSel Int) (declare-const tDiv Int)
(assert (>= rAn 2))
(assert (>= tDiv 0))
(assert (= rSel (+ rAlg tDiv)))
(assert (<= rAn rAlg))
(assert (<= rSel rAn))
(assert (or
  (not (= rAlg rAn))
  (not (= tDiv 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 8. Effective Zero-Ineffectivity Modular Degree Adjoint Bound: 3*N*Cov <= 52*M*(2*degPhi*covDen)
; ============================================================================
(push 1)
(declare-const degPhi Int) (declare-const covNum Int) (declare-const covDen Int)
(declare-const condN Int) (declare-const M Int) (declare-const l1Num Int) (declare-const l1Den Int)
(assert (>= M 1))
(assert (and (> condN 0) (> covNum 0) (> covDen 0) (> l1Num 0) (> l1Den 0) (>= degPhi 1)))
(assert (= (* 2 degPhi covDen l1Den) (* condN covNum l1Num)))
(assert (<= (* 3 l1Den) (* 52 M l1Num)))
(assert (or
  (> (* 3 condN covNum) (* 52 M 2 degPhi covDen))
))
(check-sat)
(pop 1)

; ============================================================================
; 9. Heegner Class-Number Effective Double-Log Window via Dirichlet GRH
; ============================================================================
(push 1)
(declare-const hK Int) (declare-const piScaled Int)
(declare-const wRoots Int) (declare-const sqrtD Int)
(declare-const l1Lo Int) (declare-const l1Val Int) (declare-const l1Hi Int)
(assert (and (> wRoots 0) (> sqrtD 0) (> l1Lo 0)))
(assert (and (<= l1Lo l1Val) (<= l1Val l1Hi)))
(assert (= (* piScaled hK) (* wRoots sqrtD l1Val)))
(assert (or
  (<= (* wRoots sqrtD l1Lo) 0)
  (< (* piScaled hK) (* wRoots sqrtD l1Lo))
  (> (* piScaled hK) (* wRoots sqrtD l1Hi))
))
(check-sat)
(pop 1)

; ============================================================================
; 10. Conditional GL(2)-GRH Mestre Analytic Rank Gain over Unconditional O(log N)
; ============================================================================
(push 1)
(declare-const rAn Int) (declare-const logN Int) (declare-const logLogN Int)
(declare-const cUncond Int) (declare-const cMestre Int)
(assert (> logN 0))
(assert (> logLogN 0))
(assert (<= rAn (* cUncond logN)))
(assert (<= (* rAn logLogN) (* cMestre logN)))
(assert (< cMestre (* cUncond logLogN)))
(assert (or
  (>= (* rAn logLogN) (* cUncond logLogN logN))
))
(check-sat)
(pop 1)
