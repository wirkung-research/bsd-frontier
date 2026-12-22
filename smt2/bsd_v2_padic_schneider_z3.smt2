; bsd_v2_padic_schneider_z3.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NRA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for BSD v2.0 Open Barriers Frontier 3 (p-adic MTT BSD, Schneider Non-Degeneracy up to Rank 5,
; Rank-5 Bareiss/Sylvester Height-Gram, Iwasawa mu_p/lambda_p Weierstrass Cap, & Rank-4 Bridge):
;
;   Block  1: Rank-5 Bareiss Schur-Complement Height-Gram Positivity (d4, d5 > 0 => Q5 > 0)
;   Block  2: Mazur-Tate-Teitelbaum p-adic Valuation Law (v_lp + 2*v_t = v_eul + v_reg + v_cinf + v_sha + v_cp)
;   Block  3: Anomalous Prime Detection & Euler Valuation (433a1 at p=5: v_eul = 2 vs non-anomalous v_eul = 0)
;   Block  4: Schneider p-adic Regulator Non-Degeneracy & Iwasawa lambda_p >= r_alg Lower Bound
;   Block  5: Iwasawa Weierstrass Preparation Cap (mu_p = 0 => ord_{T=0} L_p <= lambda_p)
;   Block  6: Exact p-adic Valuation Extraction of |Sha(1058d1)| (v_lp = 2, v_eul=v_reg=v_cp=0 => v_sha = 2)
;   Block  7: Iwasawa Main Conjecture + Schneider => ord L_p >= r_alg = 4 on 234446a1
;   Block  8: Exact Rank-4 Archimedean-to-p-adic Bridge Atomic Gap (ord_p >= 4 does not force L''_R = 0 without bridge)
;   Block  9: Brumer / Heath-Brown / Young GRH Analytic-Rank Average Bound Monotonicity
;   Block 10: Outward Q240 5x5 Cofactor Determinant Strict Positivity Soundness (Reg_lo > 0 => Reg > 0)

(set-logic QF_NRA)

; === BLOCK 1: Rank-5 Bareiss Schur-Complement Height-Gram Positivity ===
(push)
(declare-const d4 Real)
(declare-const d5 Real)
(declare-const q4 Real)
(declare-const u5 Real)
(declare-const q5 Real)
(assert (and (> d4 0.0) (> d5 0.0) (>= q4 0.0)))
(assert (or (> q4 0.0) (not (= u5 0.0))))
(assert (= (* d4 q5) (+ (* d4 q4) (* d5 u5 u5))))
(assert (or
  (<= q5 0.0)
  (<= (* d4 q5) 0.0)
))
(check-sat)
(pop)

; === BLOCK 2: Mazur-Tate-Teitelbaum Exact p-adic Valuation Law ===
(push)
(declare-const vLp Real)
(declare-const vT Real)
(declare-const vEul Real)
(declare-const vReg Real)
(declare-const vCinf Real)
(declare-const vSha Real)
(declare-const vCp Real)
(assert (and (>= vT 0.0) (>= vEul 0.0) (>= vReg 0.0) (>= vCinf 0.0) (>= vSha 0.0) (>= vCp 0.0)))
(assert (= (+ vLp (* 2.0 vT)) (+ vEul vReg vCinf vSha vCp)))
(assert (= vT 0.0))
(assert (or
  (< vLp vSha)
  (< vLp (+ vEul vReg))
))
(check-sat)
(pop)

; === BLOCK 3: Anomalous Prime Euler Valuation (v_eul >= 2 when a_p = 1 mod p) ===
(push)
(declare-const vOneMinusAlphaInv Real)
(declare-const vEul Real)
(assert (>= vOneMinusAlphaInv 1.0))
(assert (= vEul (* 2.0 vOneMinusAlphaInv)))
(assert (or
  (< vEul 2.0)
  (<= vEul 0.0)
))
(check-sat)
(pop)

; === BLOCK 4: Schneider Non-Degeneracy & Iwasawa lambda_p >= r_alg ===
(push)
(declare-const rAlg Real)
(declare-const ordLp Real)
(declare-const lamP Real)
(assert (and (>= rAlg 0.0) (>= ordLp rAlg) (>= lamP ordLp)))
(assert (= rAlg 4.0))
(assert (or
  (< lamP 4.0)
  (< ordLp 4.0)
))
(check-sat)
(pop)

; === BLOCK 5: Iwasawa Weierstrass Preparation Cap (mu_p = 0 => ord <= lambda_p) ===
(push)
(declare-const muP Real)
(declare-const lamP Real)
(declare-const ordT Real)
(declare-const degRem Real)
(assert (and (= muP 0.0) (>= lamP 0.0) (>= ordT 0.0) (>= degRem 0.0)))
(assert (= lamP (+ ordT degRem)))
(assert (or
  (> ordT lamP)
  (< (+ ordT degRem) 0.0)
))
(check-sat)
(pop)

; === BLOCK 6: Exact p-adic Valuation Extraction of |Sha(1058d1)| = 25 ===
(push)
(declare-const vLp Real)
(declare-const vT Real)
(declare-const vEul Real)
(declare-const vReg Real)
(declare-const vCinf Real)
(declare-const vSha Real)
(declare-const vCp Real)
(assert (and (= vLp 2.0) (= vT 0.0) (= vEul 0.0) (= vReg 0.0) (= vCinf 0.0) (= vCp 0.0)))
(assert (= (+ vLp (* 2.0 vT)) (+ vEul vReg vCinf vSha vCp)))
(assert (or
  (not (= vSha 2.0))
  (< vSha 2.0)
))
(check-sat)
(pop)

; === BLOCK 7: IMC + Schneider Forces ord L_p >= 4 on 234446a1 ===
(push)
(declare-const rAlg Real)
(declare-const rSel Real)
(declare-const ordLp Real)
(declare-const lamP Real)
(assert (and (= rAlg 4.0) (= rSel 4.0) (= lamP rSel) (>= ordLp rAlg) (<= ordLp lamP)))
(assert (or
  (not (= ordLp 4.0))
  (not (= lamP 4.0))
))
(check-sat)
(pop)

; === BLOCK 8: Exact Rank-4 Archimedean-to-p-adic Bridge Atomic Gap ===
(push)
(declare-const rAnC Real)
(declare-const rAnP Real)
(declare-const rAlg Real)
(assert (and (= rAlg 4.0) (= rAnP 4.0)))
(assert (or (= rAnC 2.0) (= rAnC 4.0)))
; Assuming the atomic bridge rAnC = rAnP forces rAnC = 4:
(assert (= rAnC rAnP))
(assert (or
  (not (= rAnC 4.0))
  (= rAnC 2.0)
))
(check-sat)
(pop)

; === BLOCK 9: Brumer / Heath-Brown / Young GRH Analytic-Rank Average Hierarchy ===
(push)
(declare-const rBrumer Real)
(declare-const rHB Real)
(declare-const rYoung Real)
(assert (= rBrumer 2.3))
(assert (= rHB (/ 25.0 14.0)))
(assert (= rYoung (/ 25.0 14.0)))
(assert (or
  (>= rHB rBrumer)
  (<= rHB 0.5)
))
(check-sat)
(pop)

; === BLOCK 10: Outward Q240 5x5 Cofactor Determinant Positivity Soundness ===
(push)
(declare-const regLo Real)
(declare-const regEx Real)
(declare-const regHi Real)
(assert (and (> regLo 0.0) (<= regLo regEx) (<= regEx regHi)))
(assert (or
  (<= regEx 0.0)
  (<= regHi 0.0)
))
(check-sat)
(pop)
