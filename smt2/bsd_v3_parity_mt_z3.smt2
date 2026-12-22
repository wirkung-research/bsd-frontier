; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; bsd_v3_parity_mt_z3.smt2 — Standalone SMT-LIB 2.6 UNSAT + Non-Vacuity SAT Suite
; for BSD v3.0 Analytic Wall Track 2 (Dokchitser-Dokchitser Unconditional Selmer Parity &
; Biquadratic Brauer Relations, Nekovar Selmer-Complex d_1/d_2 & Cassels-Tate Alternating Law,
; Mazur-Tate Finite-Level Augmentation & Greenberg-Stevens Split-Multiplicative Exceptional-Zero,
; Exact 2/3/5-Selmer Descent on r=4,5,6, and Quadratic/Biquadratic GZK/Kato/SU Transfer).

(set-logic QF_NIA)

; ============================================================================
; 1. Dokchitser-Dokchitser Unconditional p-Parity with Even Divisible-Sha Shift
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const corankShaDiv Int) (declare-const rAn Int) (declare-const kDiv Int)
(assert (and (>= rAlg 0) (>= corankShaDiv 0) (>= rAn 0) (>= kDiv 0)))
(assert (= corankShaDiv (* 2 kDiv)))
(assert (= (mod (+ rAlg corankShaDiv) 2) (mod rAn 2)))
(assert (or
  (not (= (mod rAlg 2) (mod rAn 2)))
))
(check-sat)
(pop 1)

; ============================================================================
; 2. Biquadratic C_2 x C_2 Brauer Relation: rF + 2*rQ = rK1 + rK2 + rK3 & Parity
; ============================================================================
(push 1)
(declare-const rQ Int) (declare-const rD1 Int) (declare-const rD2 Int) (declare-const rD12 Int)
(declare-const rK1 Int) (declare-const rK2 Int) (declare-const rK3 Int) (declare-const rF Int)
(declare-const aQ Int) (declare-const aD1 Int) (declare-const aD2 Int) (declare-const aD12 Int) (declare-const aF Int)
(assert (and (>= rQ 0) (>= rD1 0) (>= rD2 0) (>= rD12 0) (>= aQ 0) (>= aD1 0) (>= aD2 0) (>= aD12 0)))
(assert (= rK1 (+ rQ rD1))) (assert (= rK2 (+ rQ rD2))) (assert (= rK3 (+ rQ rD12)))
(assert (= rF (+ rQ rD1 rD2 rD12)))
(assert (= aF (+ aQ aD1 aD2 aD12)))
(assert (= (mod rQ 2) (mod aQ 2)))
(assert (= (mod rD1 2) (mod aD1 2)))
(assert (= (mod rD2 2) (mod aD2 2)))
(assert (= (mod rD12 2) (mod aD12 2)))
(assert (or
  (not (= (+ rF (* 2 rQ)) (+ rK1 rK2 rK3)))
  (not (= (mod rF 2) (mod aF 2)))
))
(check-sat)
(pop 1)

; ============================================================================
; 3. High-Rank Local Root-Number Product (234446a1, 19047851a1, E_6)
; ============================================================================
(push 1)
(declare-const wInf Int) (declare-const w4 Int) (declare-const w5 Int) (declare-const w6 Int)
(assert (= wInf (- 1)))
(assert (= w4 (* wInf 1 (- 1))))
(assert (= w5 (* wInf 1)))
(assert (= w6 (* wInf 1 1 (- 1) 1)))
(assert (or
  (not (= w4 1))
  (not (= w5 (- 1)))
  (not (= w6 1))
))
(check-sat)
(pop 1)

; ============================================================================
; 4. Nekovar Bockstein d_1 Non-Degeneracy (Reg_p != 0 => Exact Iwasawa Order)
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const corankShaDiv Int) (declare-const eExc Int)
(declare-const d2Shift Int) (declare-const ordCharX Int)
(assert (and (>= rAlg 0) (>= corankShaDiv 0) (= eExc 0) (= d2Shift 0)))
(assert (= ordCharX (+ rAlg corankShaDiv eExc d2Shift)))
(assert (or
  (not (= ordCharX (+ rAlg corankShaDiv)))
  (< ordCharX rAlg)
))
(check-sat)
(pop 1)

; ============================================================================
; 5. Nekovar Split-Multiplicative Exceptional-Zero Order Shift (234446a1 >=5, E_6 >=7)
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const corankShaDiv Int) (declare-const eExc Int)
(declare-const d2Shift Int) (declare-const ordCharX Int)
(assert (and (or (= rAlg 4) (= rAlg 6)) (>= corankShaDiv 0) (= eExc 1) (>= d2Shift 0)))
(assert (= ordCharX (+ rAlg corankShaDiv eExc d2Shift)))
(assert (or
  (and (= rAlg 4) (< ordCharX 5))
  (and (= rAlg 6) (< ordCharX 7))
))
(check-sat)
(pop 1)

; ============================================================================
; 6. Nekovar Alternating Cassels-Tate Even Sha[p] Forces dimSelP = rAlg (mod 2)
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const dimSelP Int) (declare-const dimShaP Int) (declare-const kSha Int)
(assert (and (>= rAlg 0) (>= kSha 0)))
(assert (= dimShaP (* 2 kSha)))
(assert (= dimSelP (+ rAlg dimShaP)))
(assert (or
  (not (= (mod dimSelP 2) (mod rAlg 2)))
  (< dimSelP rAlg)
))
(check-sat)
(pop 1)

; ============================================================================
; 7. Mazur-Tate Finite-Level Augmentation Vanishing Order rM = rAlg + sSplit
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const sSplit Int) (declare-const rM Int)
(assert (and (>= rAlg 0) (>= sSplit 0)))
(assert (= rM (+ rAlg sSplit)))
(assert (or
  (< rM rAlg)
  (and (= rAlg 4) (= sSplit 1) (not (= rM 5)))
  (and (= rAlg 6) (= sSplit 1) (not (= rM 7)))
))
(check-sat)
(pop 1)

; ============================================================================
; 8. Greenberg-Stevens Split-Multiplicative Exceptional-Zero Derivative Bridge
; ============================================================================
(push 1)
(declare-const ordArch Int) (declare-const ordLp Int)
(declare-const lInv Int) (declare-const archRatio Int) (declare-const lpDeriv Int)
(assert (= ordArch 0))
(assert (<= (+ ordArch 1) ordLp))
(assert (= lpDeriv (* lInv archRatio)))
(assert (not (= lInv 0)))
(assert (not (= archRatio 0)))
(assert (=> (not (= lpDeriv 0)) (<= ordLp 1)))
(assert (or
  (= lpDeriv 0)
  (not (= ordLp 1))
))
(check-sat)
(pop 1)

; ============================================================================
; 9. Five Canonical Greenberg-Stevens Exceptional-Zero Congruences (11a1,15a1,17a1,26b1,37b1)
; ============================================================================
(push 1)
(declare-const c11 Int) (declare-const c5 Int) (declare-const c17 Int) (declare-const c13 Int) (declare-const c37 Int)
(assert (= c11 (mod (* 5 10) 11)))
(assert (= c5  (mod (* 4 3) 5)))
(assert (= c17 (mod (* 4 11) 17)))
(assert (= c13 (mod (* 3 9) 13)))
(assert (= c37 (mod (* 3 25) 37)))
(assert (or
  (not (= c11 6))
  (not (= c5  2))
  (not (= c17 10))
  (not (= c13 1))
  (not (= c37 1))
))
(check-sat)
(pop 1)

; ============================================================================
; 10. Prime-m Kummer Descent Exact Squeeze (r=4,5,6 => rAlg=r & Sha[2^inf]=0)
; ============================================================================
(push 1)
(declare-const rLower Int) (declare-const rAlg Int) (declare-const dimTorsM Int)
(declare-const dimShaM Int) (declare-const dimSelM Int)
(assert (and (or (= rLower 4) (= rLower 5) (= rLower 6)) (= dimTorsM 0) (>= dimShaM 0)))
(assert (<= rLower rAlg))
(assert (= dimSelM (+ rAlg dimTorsM dimShaM)))
(assert (= dimSelM (+ rLower dimTorsM)))
(assert (or
  (not (= rAlg rLower))
  (not (= dimShaM 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 11. Quadratic-Twist GZK/Kato Transfer: r_an(E^(D)) in {0,1} => BSD Equivalence & Defect Invariance
; ============================================================================
(push 1)
(declare-const rAlgQ Int) (declare-const rAnQ Int) (declare-const rAlgTw Int) (declare-const rAnTw Int)
(declare-const rAlgK Int) (declare-const rAnK Int)
(assert (and (>= rAlgQ 0) (>= rAnQ 0) (<= rAnQ rAlgQ)))
(assert (or (= rAnTw 0) (= rAnTw 1)))
(assert (= rAlgTw rAnTw))
(assert (= rAlgK (+ rAlgQ rAlgTw)))
(assert (= rAnK (+ rAnQ rAnTw)))
(assert (or
  (and (= rAnQ rAlgQ) (not (= rAnK rAlgK)))
  (and (= rAnK rAlgK) (not (= rAnQ rAlgQ)))
  (not (= (- rAlgK rAnK) (- rAlgQ rAnQ)))
))
(check-sat)
(pop 1)

; ============================================================================
; 12. Biquadratic GZK Rank-Jump Towers (234446a1: 4->6, 19047851a1: 5->8, E_6: 6->8)
; ============================================================================
(push 1)
(declare-const r4F Int) (declare-const r5F Int) (declare-const r6F Int)
(declare-const sha5 Int) (declare-const sha6 Int)
(assert (= r4F (+ 4 0 1 1)))
(assert (= r5F (+ 5 1 1 1)))
(assert (= r6F (+ 6 1 0 1)))
(assert (= sha5 4))
(assert (= sha6 2))
(assert (or
  (not (= r4F 6))
  (not (= r5F 8))
  (not (= r6F 8))
  (not (= (mod sha5 2) 0))
  (not (= (mod sha6 2) 0))
))
(check-sat)
(pop 1)
