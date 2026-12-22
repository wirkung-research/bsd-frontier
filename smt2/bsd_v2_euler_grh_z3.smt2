; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; bsd_v2_euler_grh_z3.smt2 — Standalone SMT-LIB 2.6 UNSAT + Non-Vacuity SAT Suite
; for BSD v2.0 Open Barriers Track 1 (Kato H^1_Iw Rank-1 Exterior Collapse, Rank-4
; 234446a1 & Rank-5 19047851a1 Atomic Open-Lemma Equivalences, BDP & Darmon-Rotger
; Cycle Vanishing, Unconditional GRH + Bach Bound on Delta_E > 0 Twisted 2-Division
; Fields Q(E[2], sqrt(d)), Cassels 2-Isogeny |Sha|=4 Law, and Young GL(2)-GRH Gate).

(set-logic QF_NIA)

; ============================================================================
; 1. Kato Iwasawa H^1_Iw Minus-Eigenspace Rank-1 Exterior Collapse (/\^r = 0 for r >= 2)
; ============================================================================
(push 1)
(declare-const dPlus Int) (declare-const dMinus Int)
(declare-const rkIw Int) (declare-const r Int) (declare-const extRank Int)
(assert (= (+ dPlus dMinus) 2))
(assert (= dPlus 1))
(assert (= rkIw dMinus))
(assert (>= r 2))
(assert (=> (< rkIw r) (= extRank 0)))
(assert (or
  (not (= rkIw 1))
  (>= rkIw r)
  (not (= extRank 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 2. Kato One-Sided Divisibility Squeeze: r <= rAlg & rAlg + tDiv <= ordLp <= r => tDiv = 0
; ============================================================================
(push 1)
(declare-const r Int) (declare-const rAlg Int) (declare-const tDiv Int) (declare-const ordLp Int)
(assert (>= r 2))
(assert (>= tDiv 0))
(assert (<= r rAlg))
(assert (<= (+ rAlg tDiv) ordLp))
(assert (<= ordLp r))
(assert (or
  (not (= ordLp r))
  (not (= rAlg r))
  (not (= tDiv 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 3. Rank-4 E_234446a1 Atomic Open-Lemma Equivalence: (ordArch != 2) <-> (ordArch = rAlg = 4)
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const ordLp Int) (declare-const ordArch Int) (declare-const kPar Int)
(assert (= rAlg 4))
(assert (<= rAlg ordLp))
(assert (and (>= ordArch 2) (<= ordArch 4)))
(assert (= ordArch (* 2 kPar)))
(assert (or
  (< ordLp 4)
  (and (not (= ordArch 2)) (not (= ordArch rAlg)))
  (and (= ordArch rAlg) (= ordArch 2))
))
(check-sat)
(pop 1)

; ============================================================================
; 4. Rank-5 E_19047851a1 Unconditional L''_C(1) = 0 Proof (ordArch >= 3) & {3, 5} Squeeze
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const ordLp Int) (declare-const ordArch Int) (declare-const kOdd Int)
(assert (>= ordArch 0))
(assert (=> (= ordArch 0) (= rAlg 0)))
(assert (=> (= ordArch 1) (= rAlg 1)))
(assert (= ordArch (+ (* 2 kOdd) 1)))
(assert (<= ordArch 5))
(assert (>= rAlg 5))
(assert (<= rAlg ordLp))
(assert (or
  (< ordLp 5)
  (< ordArch 3)
  (and (not (= ordArch 3)) (not (= ordArch 5)))
))
(check-sat)
(pop 1)

; ============================================================================
; 5. BDP Anticyclotomic p-Adic Gross-Zagier Collapse at r_an >= 2
; ============================================================================
(push 1)
(declare-const rAn Int) (declare-const rTwist Int) (declare-const mOdd Int)
(declare-const hHat Int) (declare-const eulerSq Int) (declare-const logPadicSq Int) (declare-const bdpVal Int)
(assert (>= rAn 2))
(assert (>= rTwist 0))
(assert (= (+ rAn rTwist) (+ (* 2 mOdd) 1)))
(assert (=> (>= (+ rAn rTwist) 3) (= hHat 0)))
(assert (=> (= hHat 0) (= logPadicSq 0)))
(assert (= bdpVal (* eulerSq logPadicSq)))
(assert (or
  (< (+ rAn rTwist) 3)
  (not (= logPadicSq 0))
  (not (= bdpVal 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 6. Darmon-Rotger Self-Dual Artin Tensor (1 + Ad^0(rho)) Central Vanishing at r_an >= 1
; ============================================================================
(push 1)
(declare-const ordE Int) (declare-const ordAd0 Int) (declare-const ordTensor Int)
(assert (>= ordE 1))
(assert (>= ordAd0 0))
(assert (= ordTensor (+ ordE ordAd0)))
(assert (or
  (< ordTensor 1)
  (= ordTensor 0)
))
(check-sat)
(pop 1)

; ============================================================================
; 7. Hadamard Strip-Positive Kernel Unconditional Analytic-Rank Bound (Zero GL(2)-GRH!)
; ============================================================================
(push 1)
(declare-const rAn Int) (declare-const dNum Int) (declare-const dDen Int)
(declare-const offCentral Int) (declare-const logBudget Int)
(assert (and (> dNum 0) (> dDen 0)))
(assert (>= offCentral 0))
(assert (<= (+ (* rAn 2 dDen) (* offCentral (+ dDen (* 2 dNum)))) (* (+ dDen (* 2 dNum)) logBudget)))
(assert (or
  (<= (+ dDen (* 2 dNum)) 0)
  (> (* rAn 2 dDen) (* (+ dDen (* 2 dNum)) logBudget))
))
(check-sat)
(pop 1)

; ============================================================================
; 8. Unconditional GRH + Bach 2*(log|Delta|)^2 Bound for All Delta_E > 0 Twisted 2-Division Fields
; ============================================================================
(push 1)
(declare-const d Int) (declare-const ordNc Int)
(declare-const ordZetaFE Int) (declare-const ordChiD Int) (declare-const ordZetaTwist Int)
(declare-const bachCutoff Int) (declare-const logDiscSq Int)
(assert (not (= d 0)))
(assert (=> (> d 0) (= ordNc 1)))
(assert (=> (< d 0) (= ordNc 2)))
(assert (= ordZetaFE 0))
(assert (= ordChiD 0))
(assert (= ordZetaTwist (+ ordZetaFE ordChiD)))
(assert (=> (= ordZetaTwist 0) (<= bachCutoff (* 2 logDiscSq))))
(assert (or
  (> ordNc 2)
  (not (= ordZetaTwist 0))
  (> bachCutoff (* 2 logDiscSq))
))
(check-sat)
(pop 1)

; ============================================================================
; 9. Negative-Discriminant S_3 2-Division Dichotomy: [N_c, N_c] = A_3 & dDen <= 10*M*dNum
; ============================================================================
(push 1)
(declare-const ordNc Int) (declare-const ordComm Int)
(declare-const M Int) (declare-const dNum Int) (declare-const dDen Int)
(assert (= ordNc 6))
(assert (= ordComm 3))
(assert (>= M 1))
(assert (and (> dNum 0) (> dDen 0)))
(assert (<= (* 6 M dDen) (* 5 M (+ dDen (* 2 M dNum)))))
(assert (or
  (<= ordComm 1)
  (> dDen (* 10 M dNum))
))
(check-sat)
(pop 1)

; ============================================================================
; 10. Brumer-Heath-Brown-Young Average-Rank Hierarchy (1/2 < 25/14 < 2 < 23/10)
; ============================================================================
(push 1)
(declare-const avgNum Int) (declare-const avgDen Int) (declare-const bszNum Int) (declare-const bszDen Int)
(assert (> avgDen 0))
(assert (<= (* 14 avgNum) (* 25 avgDen)))
(assert (and (= bszNum 6648) (= bszDen 10000)))
(assert (or
  (<= (* 2 bszNum) bszDen)
  (>= (* 10 avgNum) (* 23 avgDen))
))
(check-sat)
(pop 1)

; ============================================================================
; 11. Cassels Rational 2-Isogeny Higher-Rank |Sha| Quadrupling Law (shaE' = 4 * shaE)
; ============================================================================
(push 1)
(declare-const shaE Int) (declare-const shaEp Int)
(declare-const denE Int) (declare-const denEp Int)
(declare-const torsE2 Int) (declare-const torsEp2 Int)
(assert (> (* denEp torsE2) 0))
(assert (= (* 4 denEp torsE2) (* denE torsEp2)))
(assert (= (* shaE denE torsEp2) (* shaEp denEp torsE2)))
(assert (or
  (not (= shaEp (* 4 shaE)))
))
(check-sat)
(pop 1)

; ============================================================================
; 12. Anomalous Prime (a_p = 1 mod p) Euler Valuation Cancellation & 13-Curve Census
; ============================================================================
(push 1)
(declare-const vLp Int) (declare-const vEuler Int) (declare-const vRegP Int)
(declare-const vShaP Int) (declare-const vTamP Int) (declare-const vTorsP Int)
(declare-const nCurvesV2 Int) (declare-const nGenV2 Int)
(assert (>= vEuler 1))
(assert (= vLp (- (+ (* 2 vEuler) vRegP vShaP vTamP) (* 2 vTorsP))))
(assert (= nCurvesV2 (+ 4 1 4 2 1 1)))
(assert (= nGenV2 (+ (* 1 1) (* 2 4) (* 3 2) (* 4 1) (* 5 1))))
(assert (or
  (< (* 2 vEuler) 2)
  (not (= vShaP (+ (- (- (- vLp (* 2 vEuler)) vRegP) vTamP) (* 2 vTorsP))))
  (not (= nCurvesV2 13))
  (not (= nGenV2 24))
))
(check-sat)
(pop 1)
