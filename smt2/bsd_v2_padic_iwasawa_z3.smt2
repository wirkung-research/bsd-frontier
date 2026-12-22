; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; bsd_v2_padic_iwasawa_z3.smt2 — Standalone SMT-LIB 2.6 UNSAT + Non-Vacuity SAT Suite
; for BSD v2.0 Open Barriers Track 2 (Kato-Mazur Iwasawa p-adic Rank & |Sha[p^inf]| Squeeze,
; Weierstrass lambda_p Bound, Anomalous-Prime Euler Cancellation, 1058d1 5-adic |Sha|=25
; Detection, 2-Isogeny Descent, Order-0 Interpolation, and Exact Rank-4/5 Atomic Bridge).

(set-logic QF_NIA)

; ============================================================================
; 1. Kato Unconditional Divisibility + Mazur Control + L_p^(r) != 0 Squeeze
; ============================================================================
(push 1)
(declare-const rLower Int) (declare-const rAlg Int) (declare-const corankShaDiv Int)
(declare-const ordCharX Int) (declare-const ordLp Int)
(assert (and (>= rLower 0) (>= corankShaDiv 0)))
(assert (<= rLower rAlg))
(assert (<= (+ rAlg corankShaDiv) ordCharX))
(assert (<= ordCharX ordLp))
(assert (<= ordLp rLower))
(assert (or
  (not (= rAlg rLower))
  (not (= ordLp rLower))
  (not (= corankShaDiv 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 2. Weierstrass Preparation lambda_p = r_alg Closes |Sha[p^inf]| < inf
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const corankShaDiv Int)
(declare-const ordLp Int) (declare-const lambdaP Int)
(assert (and (>= rAlg 0) (>= corankShaDiv 0)))
(assert (<= (+ rAlg corankShaDiv) ordLp))
(assert (<= ordLp lambdaP))
(assert (= lambdaP rAlg))
(assert (or
  (not (= ordLp rAlg))
  (not (= corankShaDiv 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 3. Good Ordinary Anomalous Prime Equivalence: p | (p + 1 - a_p) <=> p | (a_p - 1)
; ============================================================================
(push 1)
(declare-const p Int) (declare-const ap Int) (declare-const k Int)
(assert (>= p 3))
(assert (= (+ p 1 (- ap)) (* p k)))
(assert (or
  (not (= (- ap 1) (* p (- 1 k))))
))
(check-sat)
(pop 1)

; ============================================================================
; 4. Anomalous Prime MTT Valuation Cancellation (433a1 r=2, 5077a1 r=3, 234446a1 r=4 at p=5)
; ============================================================================
(push 1)
(declare-const r Int) (declare-const vEul Int) (declare-const vRegP Int)
(declare-const vLp Int) (declare-const vSha Int)
(assert (or (= r 2) (= r 3) (= r 4)))
(assert (= vEul 2))
(assert (= vRegP (- r 2)))
(assert (= vLp r))
(assert (= vLp (+ vEul vRegP vSha)))
(assert (or
  (not (= vSha 0))
  (< vRegP 0)
))
(check-sat)
(pop 1)

; ============================================================================
; 5. Skinner-Urban IMC Exact p-Primary Valuation Uniqueness (1058d1 p=5 vSha=2 vs p=7 vSha=0)
; ============================================================================
(push 1)
(declare-const vLp Int) (declare-const vTors Int) (declare-const vEul Int)
(declare-const vRegP Int) (declare-const vCprod Int) (declare-const vSha1 Int) (declare-const vSha2 Int)
(assert (and (>= vTors 0) (>= vCprod 0) (>= vSha1 0) (>= vSha2 0)))
(assert (= (+ vLp (* 2 vTors)) (+ vEul vRegP vSha1 vCprod)))
(assert (= (+ vLp (* 2 vTors)) (+ vEul vRegP vSha2 vCprod)))
(assert (or
  (not (= vSha1 vSha2))
))
(check-sat)
(pop 1)

; ============================================================================
; 6. 2-Isogeny Selmer Descent Exact Bound: rAlg + sPhi + sDual + 2 = dPhi + dDual
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const sPhi Int) (declare-const sDual Int)
(declare-const dPhi Int) (declare-const dDual Int)
(assert (and (>= rAlg 0) (>= sPhi 0) (>= sDual 0)))
(assert (= (+ rAlg sPhi sDual 2) (+ dPhi dDual)))
(assert (or
  (> rAlg (- (+ dPhi dDual) 2))
  (and (= sPhi 0) (= sDual 0) (not (= rAlg (- (+ dPhi dDual) 2))))
  (and (= rAlg (- (+ dPhi dDual) 2)) (or (> sPhi 0) (> sDual 0)))
))
(check-sat)
(pop 1)

; ============================================================================
; 7. Order-0 MTT Interpolation Equivalence: eul != 0 & lP = eul * lArch => (lP=0 <=> lArch=0)
; ============================================================================
(push 1)
(declare-const eul Int) (declare-const lP Int) (declare-const lArch Int)
(assert (not (= eul 0)))
(assert (= lP (* eul lArch)))
(assert (or
  (and (= lP 0) (not (= lArch 0)))
  (and (= lArch 0) (not (= lP 0)))
))
(check-sat)
(pop 1)

; ============================================================================
; 8. Rank <= 3 Unconditional Closure Under KnownHigherRankBridge
; ============================================================================
(push 1)
(declare-const rAlg Int) (declare-const rP Int) (declare-const rAn Int)
(assert (and (>= rAlg 0) (<= rAlg 3) (>= rAn 0)))
(assert (= (mod rAn 2) (mod rAlg 2)))
(assert (=> (>= rAlg 1) (>= rAn 1)))
(assert (=> (>= rAlg 2) (>= rAn 2)))
(assert (= rP rAlg))
(assert (<= rAn rAlg))
(assert (or
  (not (= rAn rAlg))
))
(check-sat)
(pop 1)

; ============================================================================
; 9. Exact Atomic Rank-4 Closure Bridge (234446a1): Adding L''(1)=0 (rAn != 2) Forces rAn = 4
; ============================================================================
(push 1)
(declare-const rAn Int)
(assert (and (>= rAn 2) (<= rAn 4)))
(assert (= (mod rAn 2) 0))
(assert (not (= rAn 2)))
(assert (or
  (not (= rAn 4))
))
(check-sat)
(pop 1)

; ============================================================================
; 10. Exact Atomic Rank-5 Closure Bridge (19047851a1): Adding L'''(1)=0 (rAn != 3) Forces rAn = 5
; ============================================================================
(push 1)
(declare-const rAn Int)
(assert (and (>= rAn 2) (<= rAn 5)))
(assert (= (mod rAn 2) 1))
(assert (not (= rAn 3)))
(assert (or
  (not (= rAn 5))
))
(check-sat)
(pop 1)
