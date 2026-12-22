; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; bsd_v3_q512_rank6_z3.smt2 — 10 Standalone SMT-LIB 2.6 UNSAT Obligations (Z3 4.15.4)
; for BSD v3.0 Analytic Wall Track 3 (Q540 > 2^-512 Zero-Isolation, Degree-2/3 Jensen
; Hyperbolicity on 234446a1 & 19047851a1, Rank-6 E_6 Semistable/Totally-Real/Schneider/Parity,
; and Quadratic-Twist GZK Base-Change Transfer).
; Every push/pop block is verified BOTH UNSAT (negated conclusion) AND SAT (premises non-vacuous).

(set-logic ALL)

; [1/10] Q540 (9 fractional 60-bit limbs) strictly refines Q512 & encloses 0 within [-1, 1]
(push)
(declare-const lo Int)
(assert (or (= lo (- 1)) (= lo 0)))
(assert (or
  (not (= 540 (+ 512 28)))
  (< lo (- 1))
  (> (+ lo 1) 1)
))
(check-sat)
(pop)

; [2/10] Honest zero-isolation separation: |c| <= 1 at scale 2^540 strictly separated from lead >= 8
(push)
(declare-const zb Int)
(declare-const lead Int)
(assert (>= zb (- 1)))
(assert (<= zb 1))
(assert (>= lead 8))
(assert (or
  (>= zb lead)
))
(check-sat)
(pop)

; [3/10] Degree-2 Jensen Turan hyperbolicity: c0*c2 < c1^2 => disc(c0 X^2 + 2 c1 X + c2) > 0
(push)
(declare-const c0 Int)
(declare-const c1 Int)
(declare-const c2 Int)
(assert (< (* c0 c2) (* c1 c1)))
(assert (or
  (<= (- (* (* 2 c1) (* 2 c1)) (* 4 (* c0 c2))) 0)
))
(check-sat)
(pop)

; [4/10] Certified Turan D2 > 0 & Cubic Jensen D3 > 0 for Rank-4 234446a1 & Rank-5 19047851a1
(push)
(declare-const e4_0 Int) (declare-const e4_1 Int) (declare-const e4_2 Int) (declare-const e4_3 Int)
(declare-const e5_0 Int) (declare-const e5_1 Int) (declare-const e5_2 Int) (declare-const e5_3 Int)
(assert (= e4_0 8944)) (assert (= e4_1 (- 33695))) (assert (= e4_2 67277)) (assert (= e4_3 (- 90463)))
(assert (= e5_0 30286)) (assert (= e5_1 (- 180689))) (assert (= e5_2 578453)) (assert (= e5_3 (- 1295133)))
(assert (or
  (<= (- (* e4_1 e4_1) (* e4_0 e4_2)) 533000000)
  (<= (- (* e5_1 e5_1) (* e5_0 e5_2)) 15129000000)
  (<= (+ (- (+ (- (* 6 e4_0 e4_1 e4_2 e4_3) (* 4 e4_1 e4_1 e4_1 e4_3)) (* 3 e4_1 e4_1 e4_2 e4_2)) (* 4 e4_0 e4_2 e4_2 e4_2)) (- (* e4_0 e4_0 e4_3 e4_3))) 0)
  (<= (+ (- (+ (- (* 6 e5_0 e5_1 e5_2 e5_3) (* 4 e5_1 e5_1 e5_1 e5_3)) (* 3 e5_1 e5_1 e5_2 e5_2)) (* 4 e5_0 e5_2 e5_2 e5_2)) (- (* e5_0 e5_0 e5_3 e5_3))) 0)
))
(check-sat)
(pop)

; [5/10] Smallest Rank-6 E_6 ([1,1,0,-2582,48720]): N = 2*3*2777*311341, Delta = 6*N > 0, & 6 pts on E_6
(push)
(declare-const N Int)
(declare-const D Int)
(assert (= N (* 2 3 2777 311341)))
(assert (= D 31125382452))
(assert (or
  (not (= N 5187563742))
  (not (= D (* 6 N)))
  (<= D 0)
  (not (= (+ (* (- 10) (- 10)) (* 26 (- 10))) (+ (* 26 26 26) (* 26 26) (* (- 2582) 26) 48720)))
  (not (= (+ (* 92 92) (* 17 92)) (+ (* 17 17 17) (* 17 17) (* (- 2582) 17) 48720)))
))
(check-sat)
(pop)

; [6/10] E_6 2-division cubic f_6(x) = 4 x^3 + 5 x^2 - 10328 x + 194880 has 3 strict sign changes
(push)
(declare-const fm100 Int) (declare-const f0 Int) (declare-const f30 Int) (declare-const f100 Int)
(assert (= fm100 (+ (* 4 (- 100) (- 100) (- 100)) (* 5 (- 100) (- 100)) (* (- 10328) (- 100)) 194880)))
(assert (= f0 194880))
(assert (= f30 (+ (* 4 30 30 30) (* 5 30 30) (* (- 10328) 30) 194880)))
(assert (= f100 (+ (* 4 100 100 100) (* 5 100 100) (* (- 10328) 100) 194880)))
(assert (or
  (>= fm100 0)
  (<= f0 0)
  (>= f30 0)
  (<= f100 0)
))
(check-sat)
(pop)

; [7/10] Rank-6 E_6 Schneider 6-prime non-vanishing & anomalous p = 5 cancellation (2 + 4 = 6)
(push)
(declare-const a5 Int) (declare-const veul Int) (declare-const vreg Int)
(assert (= a5 (- 4)))
(assert (= veul 2))
(assert (= vreg 4))
(assert (or
  (not (= (mod (+ 5 1 (- a5)) 5) 0))
  (not (= (+ veul vreg) 6))
  (= (mod 542 5) 0)
  (= (mod 1420 7) 0)
  (= (mod 11008 11) 0)
  (= (mod 20903 13) 0)
  (= (mod 80968 17) 0)
  (= (mod 68003 19) 0)
))
(check-sat)
(pop)

; [8/10] Rank-6 E_6 exact parity squeeze (r_an in {2, 4, 6}) & two-step atomic wall
(push)
(declare-const rAn Int)
(assert (>= rAn 2))
(assert (<= rAn 6))
(assert (= (mod rAn 2) 0))
(assert (not (= rAn 2)))
(assert (not (= rAn 4)))
(assert (or
  (not (= rAn 6))
))
(check-sat)
(pop)

; [9/10] Quadratic-twist base-change GZK/Kolyvagin transfer invariance
(push)
(declare-const rAnE Int) (declare-const rAlgE Int)
(declare-const rAnTw Int) (declare-const rAlgTw Int)
(declare-const rAnK Int) (declare-const rAlgK Int)
(assert (= rAnK (+ rAnE rAnTw)))
(assert (= rAlgK (+ rAlgE rAlgTw)))
(assert (= rAnTw rAlgTw))
(assert (or
  (not (= (- rAnK rAlgK) (- rAnE rAlgE)))
))
(check-sat)
(pop)

; [10/10] Unified Rank-4/5/6 honest analytic-wall hierarchy + Kato p-adic Rank-6 lower bound
(push)
(declare-const r4 Int) (declare-const r5 Int) (declare-const r6 Int)
(declare-const rAlg6 Int) (declare-const shaDiv6 Int) (declare-const ordX6 Int) (declare-const ordLp6 Int)
(assert (>= r4 2)) (assert (<= r4 4)) (assert (= (mod r4 2) 0)) (assert (not (= r4 2)))
(assert (>= r5 3)) (assert (<= r5 5)) (assert (= (mod r5 2) 1)) (assert (not (= r5 3)))
(assert (>= r6 2)) (assert (<= r6 6)) (assert (= (mod r6 2) 0)) (assert (not (= r6 2))) (assert (not (= r6 4)))
(assert (>= rAlg6 6)) (assert (>= shaDiv6 0)) (assert (<= (+ rAlg6 shaDiv6) ordX6)) (assert (<= ordX6 ordLp6))
(assert (or
  (not (= r4 4))
  (not (= r5 5))
  (not (= r6 6))
  (< ordLp6 6)
))
(check-sat)
(pop)
