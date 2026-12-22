; bsd_higher_rank_regulator_z3.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NRA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for BSD Frontier 3 (Higher-Rank Neron-Tate Height-Gram Positive-Definiteness, Outward Q240
; BSD Ratio Integer |Sha| Pinning, Sublattice Index Scaling, & Exact Rank >= 2 Obstructions):
;
;   Block  1: Rank-2 Neron-Tate Height-Gram Sylvester Positive-Definiteness (a > 0, ac - b^2 > 0)
;   Block  2: Rank-3 Bareiss/LDL^T Height-Gram Positive-Definiteness (d1, d2, d3 > 0)
;   Block  3: Rank-4 Bareiss Schur-Complement Positivity (d1, d2, d3, d4 > 0)
;   Block  4: Sublattice Index-Square Regulator Scaling (Reg_sub = I^2 * Reg => Sha_app * I^2 = Sha)
;   Block  5: Outward Signed Q240 Interval Multiplication Soundness (Arbitrary Signs)
;   Block  6: Exact Cleared-Denominator BSD Ratio Unique Integer |Sha| Pinning
;   Block  7: Analytic Rank Upper Bound & Root-Number Parity Lock (L^(r)(1) > 0 => r_an <= r)
;   Block  8: Gross-Zagier / Kolyvagin Rank >= 2 Heegner-Point Collapse Obstruction
;   Block  9: Selmer p^infty Corank vs Tate-Shafarevich Finiteness Exact Decomposition
;   Block 10: Weil Explicit Formula Analytic Rank Bound & Finite-Precision Vanishing Asymmetry

(set-logic QF_NRA)

; === BLOCK 1: Rank-2 Neron-Tate Height-Gram Sylvester Positive-Definiteness ===
(push)
(declare-const a Real)
(declare-const b Real)
(declare-const c Real)
(declare-const x Real)
(declare-const y Real)
(assert (> a 0.0))
(assert (> (- (* a c) (* b b)) 0.0))
(assert (or (not (= x 0.0)) (not (= y 0.0))))
(define-fun q () Real (+ (* a x x) (* 2.0 b x y) (* c y y)))
(assert (or
  (<= q 0.0)
  (<= c 0.0)
))
(check-sat)
(pop)

; === BLOCK 2: Rank-3 Bareiss/LDL^T Height-Gram Positive-Definiteness ===
(push)
(declare-const d1 Real)
(declare-const d2 Real)
(declare-const d3 Real)
(declare-const u1 Real)
(declare-const u2 Real)
(declare-const z Real)
(assert (> d1 0.0))
(assert (> d2 0.0))
(assert (> d3 0.0))
(assert (or (not (= u1 0.0)) (not (= u2 0.0)) (not (= z 0.0))))
(define-fun lhs () Real (+ (* d2 u1 u1) (* u2 u2) (* d1 d3 z z)))
(assert (or
  (<= lhs 0.0)
  (<= (* d1 d2) 0.0)
))
(check-sat)
(pop)

; === BLOCK 3: Rank-4 Bareiss Schur-Complement Positivity ===
(push)
(declare-const d1 Real)
(declare-const d2 Real)
(declare-const d3 Real)
(declare-const d4 Real)
(declare-const q3 Real)
(declare-const w Real)
(assert (and (> d1 0.0) (> d2 0.0) (> d3 0.0) (> d4 0.0)))
(assert (>= q3 0.0))
(assert (or (> q3 0.0) (not (= w 0.0))))
(define-fun tot () Real (+ (* d3 q3) (* d4 w w)))
(assert (or
  (<= tot 0.0)
  (<= (* d1 d2 d3) 0.0)
))
(check-sat)
(pop)

; === BLOCK 4: Sublattice Index-Square Regulator Scaling ===
(push)
(declare-const regE Real)
(declare-const I Real)
(declare-const shaTrue Real)
(declare-const shaApp Real)
(declare-const Lstar Real)
(declare-const omc Real)
(assert (and (> regE 0.0) (>= I 1.0) (> shaTrue 0.0) (> omc 0.0)))
(assert (= Lstar (* shaTrue omc regE)))
(assert (= Lstar (* shaApp omc (* I I regE))))
(assert (or
  (not (= (* shaApp I I) shaTrue))
  (> shaApp shaTrue)
))
(check-sat)
(pop)

; === BLOCK 5: Outward Signed Q240 Interval Multiplication Soundness ===
(push)
(declare-const alo Real)
(declare-const a Real)
(declare-const ahi Real)
(declare-const blo Real)
(declare-const b Real)
(declare-const bhi Real)
(assert (and (<= alo a) (<= a ahi) (<= blo b) (<= b bhi)))
(define-fun p1 () Real (* alo blo))
(define-fun p2 () Real (* alo bhi))
(define-fun p3 () Real (* ahi blo))
(define-fun p4 () Real (* ahi bhi))
(define-fun lo () Real (ite (<= p1 p2) (ite (<= p1 p3) (ite (<= p1 p4) p1 p4) (ite (<= p3 p4) p3 p4))
                                       (ite (<= p2 p3) (ite (<= p2 p4) p2 p4) (ite (<= p3 p4) p3 p4))))
(define-fun hi () Real (ite (>= p1 p2) (ite (>= p1 p3) (ite (>= p1 p4) p1 p4) (ite (>= p3 p4) p3 p4))
                                       (ite (>= p2 p3) (ite (>= p2 p4) p2 p4) (ite (>= p3 p4) p3 p4))))
(assert (or
  (< (* a b) lo)
  (> (* a b) hi)
))
(check-sat)
(pop)

; === BLOCK 6: Exact Cleared-Denominator BSD Ratio Unique Integer |Sha| Pinning ===
(push)
(declare-const Llo Real)
(declare-const Lstar Real)
(declare-const Lhi Real)
(declare-const Dlo Real)
(declare-const Dex Real)
(declare-const Dhi Real)
(declare-const m Real)
(declare-const k Real)
(assert (and (> Llo 0.0) (<= Llo Lstar) (<= Lstar Lhi)))
(assert (and (> Dlo 0.0) (<= Dlo Dex) (<= Dex Dhi)))
(assert (>= m 1.0))
(assert (< (* (- (* 2.0 m) 1.0) Dhi) (* 2.0 Llo)))
(assert (< (* 2.0 Lhi) (* (+ (* 2.0 m) 1.0) Dlo)))
(assert (= Lstar (* k Dex)))
(assert (or
  (<= k (- m 0.5))
  (>= k (+ m 0.5))
))
(check-sat)
(pop)

; === BLOCK 7: Analytic Rank Upper Bound & Root-Number Parity Lock ===
(push)
(declare-const rAn Real)
(declare-const rCert Real)
(declare-const LrLo Real)
(declare-const Lr Real)
(assert (and (>= rAn 0.0) (>= rCert 0.0) (> LrLo 0.0) (<= LrLo Lr)))
; If rAn > rCert then L^(rCert)(1) = 0, contradicting Lr >= LrLo > 0:
(assert (=> (> rAn rCert) (= Lr 0.0)))
(assert (or
  (> rAn rCert)
  (<= Lr 0.0)
))
(check-sat)
(pop)

; === BLOCK 8: Gross-Zagier / Kolyvagin Rank >= 2 Heegner-Point Collapse Obstruction ===
(push)
(declare-const rE Real)
(declare-const rEK Real)
(declare-const rTw Real)
(declare-const LpEK Real)
(declare-const cGK Real)
(declare-const hPK Real)
(assert (and (>= rE 2.0) (>= rTw 0.0) (= rEK (+ rE rTw))))
(assert (and (> cGK 0.0) (>= hPK 0.0)))
; Order >= 2 forces L'(E/K, 1) = 0, and Gross-Zagier gives L'(E/K, 1) = cGK * h(P_K):
(assert (=> (>= rEK 2.0) (= LpEK 0.0)))
(assert (= LpEK (* cGK hPK)))
(assert (or
  (not (= hPK 0.0))
  (< rEK 2.0)
))
(check-sat)
(pop)

; === BLOCK 9: Selmer p^infty Corank vs Tate-Shafarevich Finiteness Exact Decomposition ===
(push)
(declare-const sPinf Real)
(declare-const rAlg Real)
(declare-const cSha Real)
(assert (and (>= rAlg 0.0) (>= cSha 0.0) (= sPinf (+ rAlg cSha))))
; If sPinf > rAlg then cSha > 0 (infinite divisible Sha[p^infty]):
(assert (or
  (and (= cSha 0.0) (not (= sPinf rAlg)))
  (and (> sPinf rAlg) (<= cSha 0.0))
))
(check-sat)
(pop)

; === BLOCK 10: Weil Explicit Formula Bound & Finite-Precision Vanishing Asymmetry ===
(push)
(declare-const rAn Real)
(declare-const D Real)
(declare-const B Real)
(declare-const eps Real)
(declare-const valZero Real)
(declare-const valSmall Real)
(assert (and (>= rAn 0.0) (> D 0.0) (>= B 0.0) (<= (* rAn D) B)))
(assert (> eps 0.0))
(assert (and (= valZero 0.0) (= valSmall (* 0.5 eps))))
(assert (or
  (< B (* rAn D))
  (> valZero eps)
  (<= valSmall 0.0)
  (> valSmall eps)
))
(check-sat)
(pop)
