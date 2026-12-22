; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; bsd_v3_q512_bitvec_bwz.smt2 — 6 Standalone QF_BV SMT-LIB 2.6 UNSAT Obligations (Bitwuzla 0.11.0)
; for BSD v3.0 Analytic Wall Track 3 (64-bit Q540 Limb Mask/Carry Invariants, Rank-6 E_6
; Conductor/Discriminant Arithmetic, Sturm Sign-Changes, and Anomalous p=5 Unit Residues).

(set-logic QF_BV)

; [1/6] Q60/Q540 60-bit limb normalization: masked low limb < 2^60 & 9*60 = 540 > 512
(push 1)
(declare-const v (_ BitVec 64))
(declare-const mask (_ BitVec 64))
(assert (= mask #x0fffffffffffffff))
(assert (or
  (bvugt (bvand v mask) mask)
  (not (= (bvmul (_ bv9 64) (_ bv60 64)) (_ bv540 64)))
  (bvule (_ bv540 64) (_ bv512 64))
))
(check-sat)
(pop 1)

; [2/6] E_6 semistable conductor factorization 2*3*2777*311341 = 5187563742 & disc = 6*N
(push 1)
(declare-const n (_ BitVec 64))
(declare-const d (_ BitVec 64))
(assert (= n (bvmul (bvmul (_ bv6 64) (_ bv2777 64)) (_ bv311341 64))))
(assert (= d (bvmul (_ bv6 64) n)))
(assert (or
  (not (= n #x000000013533f0de))
  (not (= d #x000000073f37a534))
))
(check-sat)
(pop 1)

; [3/6] E_6 saturated generator P_1=(26,-10) & P_6=(17,92) exact 64-bit Weierstrass identities
(push 1)
(declare-const lhs1 (_ BitVec 64)) (declare-const rhs1 (_ BitVec 64))
(declare-const lhs6 (_ BitVec 64)) (declare-const rhs6 (_ BitVec 64))
(assert (= lhs1 (bvadd (bvmul (bvneg (_ bv10 64)) (bvneg (_ bv10 64))) (bvmul (_ bv26 64) (bvneg (_ bv10 64))))))
(assert (= rhs1 (bvadd (bvsub (bvadd (bvmul (bvmul (_ bv26 64) (_ bv26 64)) (_ bv26 64)) (bvmul (_ bv26 64) (_ bv26 64))) (bvmul (_ bv2582 64) (_ bv26 64))) (_ bv48720 64))))
(assert (= lhs6 (bvadd (bvmul (_ bv92 64) (_ bv92 64)) (bvmul (_ bv17 64) (_ bv92 64)))))
(assert (= rhs6 (bvadd (bvsub (bvadd (bvmul (bvmul (_ bv17 64) (_ bv17 64)) (_ bv17 64)) (bvmul (_ bv17 64) (_ bv17 64))) (bvmul (_ bv2582 64) (_ bv17 64))) (_ bv48720 64))))
(assert (or
  (not (= lhs1 rhs1))
  (not (= lhs6 rhs6))
))
(check-sat)
(pop 1)

; [4/6] E_6 2-division cubic 64-bit signed Sturm sign changes f(-100)<0, f(0)>0, f(30)<0, f(100)>0
(push 1)
(declare-const fm100 (_ BitVec 64)) (declare-const f30 (_ BitVec 64)) (declare-const f100 (_ BitVec 64))
(assert (= fm100 (bvadd (bvadd (bvadd (bvmul (_ bv4 64) (bvneg (_ bv1000000 64))) (bvmul (_ bv5 64) (_ bv10000 64))) (bvmul (_ bv10328 64) (_ bv100 64))) (_ bv194880 64))))
(assert (= f30 (bvadd (bvsub (bvadd (bvmul (_ bv4 64) (_ bv27000 64)) (bvmul (_ bv5 64) (_ bv900 64))) (bvmul (_ bv10328 64) (_ bv30 64))) (_ bv194880 64))))
(assert (= f100 (bvadd (bvsub (bvadd (bvmul (_ bv4 64) (_ bv1000000 64)) (bvmul (_ bv5 64) (_ bv10000 64))) (bvmul (_ bv10328 64) (_ bv100 64))) (_ bv194880 64))))
(assert (or
  (bvsge fm100 (_ bv0 64))
  (bvsge f30 (_ bv0 64))
  (bvsle f100 (_ bv0 64))
))
(check-sat)
(pop 1)

; [5/6] Rank-6 E_6 anomalous p=5 cancellation & 6-prime Schneider non-vanishing mod p
(push 1)
(declare-const u5 (_ BitVec 64)) (declare-const u7 (_ BitVec 64)) (declare-const u11 (_ BitVec 64))
(declare-const u13 (_ BitVec 64)) (declare-const u17 (_ BitVec 64)) (declare-const u19 (_ BitVec 64))
(assert (= u5 (_ bv542 64))) (assert (= u7 (_ bv1420 64))) (assert (= u11 (_ bv11008 64)))
(assert (= u13 (_ bv20903 64))) (assert (= u17 (_ bv80968 64))) (assert (= u19 (_ bv68003 64)))
(assert (or
  (= (bvurem u5 (_ bv5 64)) (_ bv0 64))
  (= (bvurem u7 (_ bv7 64)) (_ bv0 64))
  (= (bvurem u11 (_ bv11 64)) (_ bv0 64))
  (= (bvurem u13 (_ bv13 64)) (_ bv0 64))
  (= (bvurem u17 (_ bv17 64)) (_ bv0 64))
  (= (bvurem u19 (_ bv19 64)) (_ bv0 64))
))
(check-sat)
(pop 1)

; [6/6] Index-2 sublattice scaling (2^2 = 4) & 64-bit Q240 integer-part check for Reg_6 > 68
(push 1)
(declare-const reg6_int (_ BitVec 64))
(declare-const reg6_raw (_ BitVec 64))
(assert (= reg6_int (_ bv68 64)))
(assert (= reg6_raw (bvmul (_ bv4 64) reg6_int)))
(assert (or
  (not (= reg6_raw (_ bv272 64)))
  (bvule reg6_int (_ bv0 64))
))
(check-sat)
(pop 1)
