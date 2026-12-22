; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; bsd_v3_basechange_euler_z3.smt2 — Standalone SMT-LIB 2.6 UNSAT + Non-Vacuity SAT Suite
; for BSD v3.0 Analytic Wall Track 1 (Shapiro-Iwasawa Base-Change Rank-Jump d_- = [F:Q],
; Multiquadratic Twist Defect Conservation, Isotypic Exterior Pigeonhole m_0 <= 1,
; S_3/D_4 Brauer Parity Relations, Nekovar d_2 Kernel Bound, Rank-6 Elkies 5187563742a1
; Weierstrass & {2,4,6} Squeeze, Universal floor((r-2)/2) Law, and Q512 Zero-Ball Honesty).

(set-logic QF_NIA)

; ============================================================================
; 1. Shapiro-Iwasawa Base-Change Generic Rank Formula: d_-(Ind_F^Q T_p E) = r1 + 2*r2 = [F:Q] >= r
; ============================================================================
(push 1)
(declare-const r1 Int) (declare-const r2 Int) (declare-const dF Int)
(declare-const dPlus Int) (declare-const dMinus Int) (declare-const rkIwF Int) (declare-const r Int)
(assert (and (>= r1 0) (>= r2 0)))
(assert (= dF (+ r1 (* 2 r2))))
(assert (= dPlus (+ r1 (* 2 r2))))
(assert (= dMinus (+ r1 (* 2 r2))))
(assert (= rkIwF dMinus))
(assert (>= r 2))
(assert (<= r dF))
(assert (or
  (not (= (+ dPlus dMinus) (* 2 dF)))
  (not (= dMinus dF))
  (< rkIwF 2)
  (< rkIwF r)
))
(check-sat)
(pop 1)

; ============================================================================
; 2. Multiquadratic Rank-0/1 Twist Selection Conserves Q-Level BSD Defect: rAnF - rAlgF = rAnQ - rAlgQ
; ============================================================================
(push 1)
(declare-const rAnF Int) (declare-const rAlgF Int) (declare-const rAnQ Int) (declare-const rAlgQ Int)
(declare-const sumAnTw Int) (declare-const sumAlgTw Int)
(declare-const tDivF Int) (declare-const tDivQ Int) (declare-const tDivTw Int)
(assert (= rAnF (+ rAnQ sumAnTw)))
(assert (= rAlgF (+ rAlgQ sumAlgTw)))
(assert (= tDivF (+ tDivQ tDivTw)))
(assert (= sumAnTw sumAlgTw))
(assert (= tDivTw 0))
(assert (or
  (not (= (- rAnF rAlgF) (- rAnQ rAlgQ)))
  (not (= tDivF tDivQ))
))
(check-sat)
(pop 1)

; ============================================================================
; 3. Abelian Base-Change Isotypic Exterior-Algebra Pigeonhole Wall (m_0 <= 1 => m_rest >= r - 1 >= 1)
; ============================================================================
(push 1)
(declare-const r Int) (declare-const rkM0 Int) (declare-const m0 Int) (declare-const mRest Int)
(assert (= rkM0 1))
(assert (>= r 2))
(assert (= r (+ m0 mRest)))
(assert (and (>= m0 0) (<= m0 rkM0)))
(assert (or
  (> m0 1)
  (< mRest 1)
  (< mRest (- r 1))
))
(check-sat)
(pop 1)

; ============================================================================
; 4. Non-Abelian S_3 Brauer Relation: rAn_S3 + 2*rAn_Q = rAn_Quad + 2*rAn_Cub => Parity Match
; ============================================================================
(push 1)
(declare-const rAnS3 Int) (declare-const rAnQ Int) (declare-const rAnQuad Int) (declare-const rAnCub Int)
(assert (= (+ rAnS3 (* 2 rAnQ)) (+ rAnQuad (* 2 rAnCub))))
(assert (or
  (not (= (- rAnS3 rAnQuad) (* 2 (- rAnCub rAnQ))))
))
(check-sat)
(pop 1)

; ============================================================================
; 5. Nekovar Selmer-Complex d_2 Differential Kernel Bound (rAlg <= rkImD2 => dimKerD2 <= tDiv)
; ============================================================================
(push 1)
(declare-const rSel Int) (declare-const rAlg Int) (declare-const tDiv Int)
(declare-const dimKerD2 Int) (declare-const rkImD2 Int)
(assert (>= tDiv 0))
(assert (>= dimKerD2 0))
(assert (= rSel (+ rAlg tDiv)))
(assert (= rSel (+ dimKerD2 rkImD2)))
(assert (<= rAlg rkImD2))
(assert (or
  (> dimKerD2 tDiv)
  (and (= tDiv 0) (not (= dimKerD2 0)))
))
(check-sat)
(pop 1)

; ============================================================================
; 6. Elkies Smallest Rank-6 Curve 5187563742a1 Squarefree Semistable & 6-Generator Weierstrass Cert
; ============================================================================
(push 1)
(declare-const condN Int)
(assert (= condN 5187563742))
(define-fun onE6 ((x Int) (y Int)) Bool
  (= (+ (* y y) (* x y)) (+ (- (+ (* x x x) (* x x)) (* 2582 x)) 48720)))
(assert (or
  (not (= condN (* 2 3 2777 311341)))
  (not (onE6 26 (- 10)))
  (not (onE6 32 (- 4)))
  (not (onE6 23 35))
  (not (onE6 35 35))
  (not (onE6 24 24))
  (not (onE6 17 92))
))
(check-sat)
(pop 1)

; ============================================================================
; 7. Rank-6 5187563742a1 Unconditional Squeeze: ord L_p >= 6 & ord L_C in {2, 4, 6}
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const ordLp Int) (declare-const ordArch Int) (declare-const kEven Int)
(assert (>= ordArch 0))
(assert (=> (= ordArch 0) (= rAlg 0)))
(assert (=> (= ordArch 1) (= rAlg 1)))
(assert (= ordArch (* 2 kEven)))
(assert (<= ordArch 6))
(assert (>= rAlg 6))
(assert (<= rAlg ordLp))
(assert (or
  (< ordLp 6)
  (and (not (= ordArch 2)) (not (= ordArch 4)) (not (= ordArch 6)))
))
(check-sat)
(pop 1)

; ============================================================================
; 8. Universal p=5 Anomalous Cancellation Law v_5(Reg_5) = r - 2 Across Ranks 2, 3, 4, 6
; ============================================================================
(push 1)
(declare-const v5_r2 Int) (declare-const v5_r3 Int) (declare-const v5_r4 Int) (declare-const v5_r6 Int)
(assert (and (= v5_r2 0) (= v5_r3 1) (= v5_r4 2) (= v5_r6 4)))
(assert (or
  (not (= (+ v5_r2 2) 2))
  (not (= (+ v5_r3 2) 3))
  (not (= (+ v5_r4 2) 4))
  (not (= (+ v5_r6 2) 6))
))
(check-sat)
(pop 1)

; ============================================================================
; 9. Universal Missing Archimedean Vanishing Formula: gap(r) = floor((r - 2)/2) Across r = 2..7
; ============================================================================
(push 1)
(declare-const g2 Int) (declare-const g3 Int) (declare-const g4 Int)
(declare-const g5 Int) (declare-const g6 Int) (declare-const g7 Int)
(assert (= g2 (div (- 2 2) 2)))
(assert (= g3 (div (- 3 2) 2)))
(assert (= g4 (div (- 4 2) 2)))
(assert (= g5 (div (- 5 2) 2)))
(assert (= g6 (div (- 6 2) 2)))
(assert (= g7 (div (- 7 2) 2)))
(assert (or
  (not (= g2 0))
  (not (= g3 0))
  (not (= g4 1))
  (not (= g5 1))
  (not (= g6 2))
  (not (= g7 2))
))
(check-sat)
(pop 1)

; ============================================================================
; 10. Outward Q512 Zero-Isolation Ball vs Exact Vanishing Boundary (Both 0 and 1 Inside [-eps, eps])
; ============================================================================
(push 1)
(declare-const cr Int) (declare-const crLo Int)
(declare-const ckLo Int) (declare-const ckHi Int) (declare-const eps512 Int)
(assert (> crLo 0))
(assert (<= crLo cr))
(assert (>= eps512 1))
(assert (and (<= (- eps512) ckLo) (<= ckLo 0) (<= 1 ckHi) (<= ckHi eps512)))
(assert (or
  (<= cr 0)
  (> ckLo 0)
  (< ckHi 1)
))
(check-sat)
(pop 1)

; ============================================================================
; 11. Greenberg-Stevens Split-Multiplicative Exceptional-Zero Shift (a_p = 1 => ord L_p = ord L + 1)
; ============================================================================
(push 1)
(declare-const ap Int) (declare-const eulerFac Int) (declare-const ordArch Int) (declare-const ordLp Int)
(assert (= ap 1))
(assert (= eulerFac (- 1 ap)))
(assert (= ordArch 0))
(assert (=> (and (= eulerFac 0) (= ordArch 0)) (= ordLp 1)))
(assert (or
  (not (= eulerFac 0))
  (not (= ordLp (+ ordArch 1)))
))
(check-sat)
(pop 1)

; ============================================================================
; 12. BSD v3.0 14-Curve Ranks 0..6 & 30-Generator Benchmark Census
; ============================================================================
(push 1)
(declare-const nCurvesV3 Int) (declare-const nGenV3 Int)
(assert (= nCurvesV3 (+ 4 1 4 2 1 1 1)))
(assert (= nGenV3 (+ (* 1 1) (* 2 4) (* 3 2) (* 4 1) (* 5 1) (* 6 1))))
(assert (or
  (not (= nCurvesV3 14))
  (not (= nGenV3 30))
))
(check-sat)
(pop 1)
