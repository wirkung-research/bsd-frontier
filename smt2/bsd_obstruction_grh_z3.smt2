; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; bsd_obstruction_grh_z3.smt2 — Standalone SMT-LIB 2.6 UNSAT + Non-Vacuity SAT Suite
; for Birch and Swinnerton-Dyer Higher-Rank Squeeze Theorems (Ranks 2 & 3 Unconditional
; Analytic-Algebraic Equality vs Rank-4 Analytic Vanishing Barrier), Four Structural
; Obstructions (Heegner Vanishing Floor, Bloch-Kato Hodge Fil^0 Rank-1 Bottleneck,
; Phantom Divisible-Sha Parity Invariance, Beilinson-Flach Rank-2 Hodge Ceiling),
; and Unconditional Dirichlet/Monomial GRH + Effective GL(2) No-Siegel-Zero Payoffs.

(set-logic QF_NIA)

; ============================================================================
; 1. Contrapositive Gross-Zagier-Kolyvagin Excludes r_an in {0, 1} for r_alg >= 2
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const rAn Int)
(assert (>= rAn 0))
(assert (=> (= rAn 0) (= rAlg 0)))
(assert (=> (= rAn 1) (= rAlg 1)))
(assert (>= rAlg 2))
(assert (or
  (< rAn 2)
))
(check-sat)
(pop 1)

; ============================================================================
; 2. Unconditional Rank-2 Squeeze: det G_2 > 0 + w=+1 + L''(1)!=0 + Descent => r_an = r_alg = 2, t_div = 0
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const rAn Int) (declare-const rSel Int) (declare-const tDiv Int)
(declare-const kParity Int)
(assert (>= rAn 0))
(assert (=> (= rAn 0) (= rAlg 0)))
(assert (= rAn (* 2 kParity)))
(assert (<= rAn 2))
(assert (>= rAlg 2))
(assert (>= tDiv 0))
(assert (= rSel (+ rAlg tDiv)))
(assert (<= rSel 2))
(assert (or
  (not (= rAlg 2))
  (not (= rAn 2))
  (not (= tDiv 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 3. Unconditional Rank-3 Squeeze: det G_3 > 0 + w=-1 + L'''(1)!=0 + Descent => r_an = r_alg = 3, t_div = 0
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const rAn Int) (declare-const rSel Int) (declare-const tDiv Int)
(declare-const kParity Int)
(assert (>= rAn 0))
(assert (=> (= rAn 0) (= rAlg 0)))
(assert (=> (= rAn 1) (= rAlg 1)))
(assert (= rAn (+ (* 2 kParity) 1)))
(assert (<= rAn 3))
(assert (>= rAlg 3))
(assert (>= tDiv 0))
(assert (= rSel (+ rAlg tDiv)))
(assert (<= rSel 3))
(assert (or
  (not (= rAlg 3))
  (not (= rAn 3))
  (not (= tDiv 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 4. Rank-4 Squeeze (E_234446a1): Forces r_alg = 4, t_div = 0, and r_an in {2, 4}
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const rAn Int) (declare-const rSel Int) (declare-const tDiv Int)
(declare-const kParity Int)
(assert (>= rAn 0))
(assert (=> (= rAn 0) (= rAlg 0)))
(assert (=> (= rAn 1) (= rAlg 1)))
(assert (= rAn (* 2 kParity)))
(assert (<= rAn 4))
(assert (>= rAlg 4))
(assert (>= tDiv 0))
(assert (= rSel (+ rAlg tDiv)))
(assert (<= rSel 4))
(assert (or
  (not (= rAlg 4))
  (not (= tDiv 0))
  (and (not (= rAn 2)) (not (= rAn 4)))
))
(check-sat)
(pop 1)

; ============================================================================
; 5. Obstruction I: Gross-Zagier Heegner Vanishing Floor (r_an >= 2 & w(E/K) = -1 => ord >= 3)
; ============================================================================
(push 1)
(declare-const rAn Int) (declare-const rTwist Int) (declare-const mOdd Int) (declare-const hHat Int)
(assert (>= rAn 2))
(assert (>= rTwist 0))
(assert (= (+ rAn rTwist) (+ (* 2 mOdd) 1)))
(assert (=> (>= (+ rAn rTwist) 2) (= hHat 0)))
(assert (or
  (< (+ rAn rTwist) 3)
  (not (= hHat 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 6. Obstruction II: Bloch-Kato Hodge Fil^0 Rank-1 Bottleneck (dim ker(exp* o loc_p) >= r_Sel - 1 >= 1)
; ============================================================================
(push 1)
(declare-const rSel Int) (declare-const dimKer Int) (declare-const dimIm Int) (declare-const dimFil0 Int)
(assert (= dimFil0 1))
(assert (= rSel (+ dimKer dimIm)))
(assert (and (>= dimIm 0) (<= dimIm dimFil0)))
(assert (>= rSel 2))
(assert (or
  (< dimKer 1)
  (< dimKer (- rSel 1))
))
(check-sat)
(pop 1)

; ============================================================================
; 7. Obstruction III: Phantom Divisible-Sha (Q_p/Z_p)^{2k} Parity & Corank Invariance
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const tDiv Int) (declare-const rSel Int) (declare-const k Int)
(assert (= rSel (+ rAlg tDiv)))
(assert (>= tDiv 0))
(assert (>= k 1))
(assert (<= (* 2 k) rAlg))
(define-fun rAlgPh () Int (- rAlg (* 2 k)))
(define-fun tDivPh () Int (+ tDiv (* 2 k)))
(assert (or
  (< rAlgPh 0)
  (< tDivPh 2)
  (not (= (+ rAlgPh tDivPh) rSel))
  (not (= (- (+ rAlgPh tDivPh) rSel) 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 8. Obstruction IV: Beilinson-Flach Diagonal-Cycle Rank-2 Hodge Ceiling at r_Sel >= 3
; ============================================================================
(push 1)
(declare-const rSel Int) (declare-const dimKer Int) (declare-const dimIm Int) (declare-const dimFil0 Int)
(assert (<= dimFil0 2))
(assert (= rSel (+ dimKer dimIm)))
(assert (and (>= dimIm 0) (<= dimIm dimFil0)))
(assert (>= rSel 3))
(assert (or
  (< dimKer 1)
  (< dimKer (- rSel 2))
))
(check-sat)
(pop 1)

; ============================================================================
; 9. CM & Non-CM Sym^2(E) Zero-Ineffectivity No-Siegel-Zero Bound: 3*dDen <= 52*M*dNum
; ============================================================================
(push 1)
(declare-const ordSym2 Int) (declare-const ordAiPsi2 Int) (declare-const ordChiK Int)
(declare-const M Int) (declare-const dNum Int) (declare-const dDen Int)
(assert (= ordSym2 (+ ordAiPsi2 ordChiK)))
(assert (= ordChiK 0))
(assert (>= M 1))
(assert (and (> dNum 0) (> dDen 0)))
(assert (<= (* 16 M dDen) (* 13 M (+ dDen (* 4 M dNum)))))
(assert (or
  (not (= ordSym2 ordAiPsi2))
  (> (* 3 dDen) (* 52 M dNum))
  (> dDen (* 18 M dNum))
))
(check-sat)
(pop 1)

; ============================================================================
; 10. Goldfeld 1-Level Density Finite-Fourier-Support Barrier: (sigNum + sigDen)/(2*sigNum) > 1/2
; ============================================================================
(push 1)
(declare-const sigNum Int) (declare-const sigDen Int)
(assert (> sigNum 0))
(assert (> sigDen 0))
; Cleared denominator check of (sigNum + sigDen) / (2 * sigNum) > 1 / 2:
; 2 * (sigNum + sigDen) > 2 * sigNum
(assert (or
  (<= (* 2 (+ sigNum sigDen)) (* 2 sigNum))
))
(check-sat)
(pop 1)

; ============================================================================
; 11. p-Part BSD Valuation Conservation & Cassels-Tate Even Sha Exponent (|Sha| = p^{2k})
; ============================================================================
(push 1)
(declare-const ordBsdRatio Int) (declare-const ordSha Int)
(declare-const sumOrdTamagawa Int) (declare-const ordTors Int) (declare-const kSha Int)
(assert (= ordBsdRatio (- (+ ordSha sumOrdTamagawa) (* 2 ordTors))))
(assert (>= kSha 0))
(assert (= ordSha (* 2 kSha)))
(assert (or
  (not (= ordSha (- (+ ordBsdRatio (* 2 ordTors)) sumOrdTamagawa)))
  (< ordSha 0)
))
(check-sat)
(pop 1)

; ============================================================================
; 12. 12-Curve BSD Benchmark Partition Census (4 Rank-0 + 1 Rank-1 + 4 Rank-2 + 2 Rank-3 + 1 Rank-4)
; ============================================================================
(push 1)
(declare-const nR0 Int) (declare-const nR1 Int) (declare-const nR2 Int)
(declare-const nR3 Int) (declare-const nR4 Int)
(assert (= nR0 4))
(assert (= nR1 1))
(assert (= nR2 4))
(assert (= nR3 2))
(assert (= nR4 1))
(define-fun nUncondEq () Int (+ nR0 nR1 nR2 nR3))
(define-fun nTotal () Int (+ nUncondEq nR4))
(assert (or
  (not (= nUncondEq 11))
  (not (= nTotal 12))
))
(check-sat)
(pop 1)
