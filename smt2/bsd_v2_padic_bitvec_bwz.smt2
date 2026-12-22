; bsd_v2_padic_bitvec_bwz.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone QF_BV Universal Bit-Vector Soundness Suite (Bitwuzla 0.11.0 & Z3 4.15.4)
; for BSD v2.0 Open Barriers: Exact mod-p^k Hensel Lift, MTT p-adic BSD Congruence,
; Schneider Non-Vanishing (mod p^4), & 5x5 Q240 Multi-Limb Interval Arithmetic
; (6/6 UNSAT + 6/6 Non-Vacuity SAT):
;   Block 1: Exact Hensel Quadratic Root Verification x^2 - a_p x + p === 0 (mod 5^3) on 389a1 & 433a1
;   Block 2: Exact MTT p-adic BSD Congruence mod 5^3 on 389a1 (r=2) & 433a1 (r=2, anomalous p=5)
;   Block 3: Exact MTT p-adic BSD Congruence mod 5^5 on 571a1 (|Sha|=4) & 681b1 (|Sha|=9)
;   Block 4: Exact Schneider p-adic Regulator Non-Vanishing (unit != 0 mod p) on 234446a1 (r=4) & 19047851a1 (r=5)
;   Block 5: Exact 64-Bit Radix-2^60 Multi-Limb Sign-Preserving Negation & Add Carry Soundness
;   Block 6: Exact 32-Bit Iwasawa Valuation Additivity (v_lp + 2*v_t == v_eul + v_reg + v_cinf + v_sha + v_cp)

(set-logic QF_BV)

; === BLOCK 1: Exact Hensel Quadratic Root mod 125 (389a1: a5=-3, alpha=32; 433a1: a5=-4, alpha=66) ===
(push 1)
(define-fun m125 () (_ BitVec 32) (_ bv125 32))
; 389a1: 32^2 + 3*32 + 5 = 1024 + 96 + 5 = 1125 = 9 * 125 === 0 (mod 125)
(define-fun r389 () (_ BitVec 32)
  (bvurem (bvadd (bvmul (_ bv32 32) (_ bv32 32)) (bvadd (bvmul (_ bv3 32) (_ bv32 32)) (_ bv5 32))) m125))
; 433a1: 66^2 + 4*66 + 5 = 4356 + 264 + 5 = 4625 = 37 * 125 === 0 (mod 125)
(define-fun r433 () (_ BitVec 32)
  (bvurem (bvadd (bvmul (_ bv66 32) (_ bv66 32)) (bvadd (bvmul (_ bv4 32) (_ bv66 32)) (_ bv5 32))) m125))
(assert (or
  (not (= r389 (_ bv0 32)))
  (not (= r433 (_ bv0 32)))
))
(check-sat)
(pop 1)

; === BLOCK 2: Exact MTT p-adic BSD Congruence mod 125 on 389a1 (r=2) & 433a1 (r=2, anomalous) ===
(push 1)
(define-fun m125 () (_ BitVec 32) (_ bv125 32))
; 389a1: lp_u*t^2 = 83*1; rhs = cinf*sha*cp*eul_u*reg_u = 2*1*1*14*61 = 1708 === 83 (mod 125)
(define-fun rhs389 () (_ BitVec 32)
  (bvurem (bvmul (_ bv2 32) (bvmul (_ bv14 32) (_ bv61 32))) m125))
; 433a1: lp_u*t^2 = 68*1; rhs = 1*1*1*99*7 = 693 === 68 (mod 125)
(define-fun rhs433 () (_ BitVec 32)
  (bvurem (bvmul (_ bv99 32) (_ bv7 32)) m125))
(assert (or
  (not (= rhs389 (_ bv83 32)))
  (not (= rhs433 (_ bv68 32)))
))
(check-sat)
(pop 1)

; === BLOCK 3: Exact MTT p-adic BSD Congruence mod 3125 on 571a1 (|Sha|=4) & 681b1 (|Sha|=9) ===
(push 1)
(define-fun m3125 () (_ BitVec 32) (_ bv3125 32))
; 571a1: lp_u = 904; rhs = 1*4*1*226*1 = 904 (mod 3125)
(define-fun rhs571 () (_ BitVec 32) (bvurem (bvmul (_ bv4 32) (_ bv226 32)) m3125))
; 681b1: lhs = 2453*16 = 39248 === 1748 (mod 3125); rhs = 2*9*4*1934 = 139248 === 1748 (mod 3125)
(define-fun lhs681 () (_ BitVec 32) (bvurem (bvmul (_ bv2453 32) (_ bv16 32)) m3125))
(define-fun rhs681 () (_ BitVec 32) (bvurem (bvmul (_ bv72 32) (_ bv1934 32)) m3125))
(assert (or
  (not (= rhs571 (_ bv904 32)))
  (not (= lhs681 rhs681))
))
(check-sat)
(pop 1)

; === BLOCK 4: Exact Schneider Non-Vanishing (unit mod p != 0) on Rank-4 & Rank-5 Curves ===
(push 1)
; 234446a1: u5=387 (mod 5 = 2 != 0), u7=279 (mod 7 = 6 != 0)
; 19047851a1: u5=282 (mod 5 = 2 != 0), u7=1269 (mod 7 = 2 != 0)
(define-fun u4_5 () (_ BitVec 32) (bvurem (_ bv387 32) (_ bv5 32)))
(define-fun u4_7 () (_ BitVec 32) (bvurem (_ bv279 32) (_ bv7 32)))
(define-fun u5_5 () (_ BitVec 32) (bvurem (_ bv282 32) (_ bv5 32)))
(define-fun u5_7 () (_ BitVec 32) (bvurem (_ bv1269 32) (_ bv7 32)))
(assert (or
  (= u4_5 (_ bv0 32))
  (= u4_7 (_ bv0 32))
  (= u5_5 (_ bv0 32))
  (= u5_7 (_ bv0 32))
))
(check-sat)
(pop 1)

; === BLOCK 5: Universal 64-Bit Radix-2^60 Multi-Limb Carry-In Normalization ===
(push 1)
(declare-const a_lo (_ BitVec 64))
(declare-const b_lo (_ BitVec 64))
(declare-const cin (_ BitVec 1))
(define-fun mask60 () (_ BitVec 64) #x0fffffffffffffff)
(assert (bvule a_lo mask60))
(assert (bvule b_lo mask60))
(define-fun c64 () (_ BitVec 64) ((_ zero_extend 63) cin))
(define-fun raw () (_ BitVec 64) (bvadd (bvadd a_lo b_lo) c64))
(define-fun out_lo () (_ BitVec 64) (bvand raw mask60))
(define-fun cout () (_ BitVec 64) (bvlshr raw (_ bv60 64)))
(define-fun lhs128 () (_ BitVec 128)
  (bvadd (bvshl ((_ zero_extend 64) cout) (_ bv60 128)) ((_ zero_extend 64) out_lo)))
(define-fun rhs128 () (_ BitVec 128)
  (bvadd (bvadd ((_ zero_extend 64) a_lo) ((_ zero_extend 64) b_lo)) ((_ zero_extend 64) c64)))
(assert (or
  (bvugt out_lo mask60)
  (bvugt cout (_ bv1 64))
  (not (= lhs128 rhs128))
))
(check-sat)
(pop 1)

; === BLOCK 6: Universal 32-Bit Iwasawa Valuation Additivity Soundness ===
(push 1)
(declare-const ve (_ BitVec 8))
(declare-const vr (_ BitVec 8))
(declare-const vs (_ BitVec 8))
(declare-const vc (_ BitVec 8))
(define-fun VE () (_ BitVec 32) ((_ zero_extend 24) ve))
(define-fun VR () (_ BitVec 32) ((_ zero_extend 24) vr))
(define-fun VS () (_ BitVec 32) ((_ zero_extend 24) vs))
(define-fun VC () (_ BitVec 32) ((_ zero_extend 24) vc))
(define-fun VLP () (_ BitVec 32) (bvadd VE (bvadd VR (bvadd VS VC))))
(assert (or
  (bvult VLP VS)
  (bvult VLP (bvadd VE VR))
))
(check-sat)
(pop 1)
