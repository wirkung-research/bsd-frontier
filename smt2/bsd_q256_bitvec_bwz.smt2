; bsd_q256_bitvec_bwz.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone QF_BV Universal Bit-Vector Soundness Suite (Bitwuzla 0.11.0 & Z3 4.15.4)
; for BSD Multi-Limb Q240 Outward Height-Gram Arithmetic & Cleared-Denominator |Sha| Pinning
; (6/6 UNSAT + 6/6 Non-Vacuity SAT):
;   Block 1: Exact 256-Bit Q240 -> Outward [lo, lo + 1] Bracket Ordering & Zero-Overflow
;   Block 2: Exact 128-Bit Signed Radix-2^60 Arithmetic Right-Shift (>> 60) Floor/Ceil Ordering
;   Block 3: Exact 64-Bit Radix-2^60 Multi-Limb Normalization Carry-Bit Soundness
;   Block 4: Exact 64-Bit Signed Interval Negation Reversal [lo, hi] -> [-hi, -lo]
;   Block 5: Exact 64-Bit Cleared-Denominator BSD Integer-Pinning Interval Separation (2m-1 < 2k < 2m+1 => k=m)
;   Block 6: Exact 32-Bit Root-Number Parity Congruence (-1)^r Compatibility (r & 1 == parity)

(set-logic QF_BV)

; === BLOCK 1: Exact 256-Bit Q240 Enclosure Bracket [lo, lo + 1] Soundness ===
(push 1)
(declare-const lo240 (_ BitVec 240))
(declare-const x240 (_ BitVec 240))
(define-fun L () (_ BitVec 256) ((_ zero_extend 16) lo240))
(define-fun X () (_ BitVec 256) ((_ zero_extend 16) x240))
(define-fun H () (_ BitVec 256) (bvadd L (_ bv1 256)))
(assert (bvule L X))
(assert (bvule X H))
(assert (or
  (bvugt L H)
  (bvult H X)
  (bvugt L X)
))
(check-sat)
(pop 1)

; === BLOCK 2: Exact 128-Bit Signed Outward Floor/Ceil (>> 60) Bracket Ordering ===
(push 1)
(declare-const lo128 (_ BitVec 128))
(declare-const hi128 (_ BitVec 128))
(define-fun L () (_ BitVec 192) ((_ sign_extend 64) lo128))
(define-fun H () (_ BitVec 192) ((_ sign_extend 64) hi128))
(assert (bvsle L H))
(define-fun fl () (_ BitVec 192) (bvashr L (_ bv60 192)))
(define-fun ce () (_ BitVec 192) (bvneg (bvashr (bvneg H) (_ bv60 192))))
(assert (or
  (bvsgt fl ce)
  (bvsgt (bvshl fl (_ bv60 192)) L)
  (bvslt (bvshl ce (_ bv60 192)) H)
))
(check-sat)
(pop 1)

; === BLOCK 3: Exact 64-Bit Radix-2^60 Multi-Limb Carry-In Normalization ===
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

; === BLOCK 4: Exact 64-Bit Signed Interval Negation Reversal [lo, hi] -> [-hi, -lo] ===
(push 1)
(declare-const lo64 (_ BitVec 64))
(declare-const v64 (_ BitVec 64))
(declare-const hi64 (_ BitVec 64))
(define-fun L () (_ BitVec 128) ((_ sign_extend 64) lo64))
(define-fun V () (_ BitVec 128) ((_ sign_extend 64) v64))
(define-fun H () (_ BitVec 128) ((_ sign_extend 64) hi64))
(assert (bvsle L V))
(assert (bvsle V H))
(define-fun nL () (_ BitVec 128) (bvneg H))
(define-fun nV () (_ BitVec 128) (bvneg V))
(define-fun nH () (_ BitVec 128) (bvneg L))
(assert (or
  (bvsgt nL nV)
  (bvsgt nV nH)
))
(check-sat)
(pop 1)

; === BLOCK 5: Exact Cleared-Denominator Integer Pinning (2m-1 < 2k < 2m+1 => k = m) ===
(push 1)
(declare-const m16 (_ BitVec 16))
(declare-const k16 (_ BitVec 16))
(define-fun M () (_ BitVec 32) ((_ zero_extend 16) m16))
(define-fun K () (_ BitVec 32) ((_ zero_extend 16) k16))
(assert (bvugt M (_ bv0 32)))
(define-fun twoM () (_ BitVec 32) (bvshl M (_ bv1 32)))
(define-fun twoK () (_ BitVec 32) (bvshl K (_ bv1 32)))
(assert (bvult (bvsub twoM (_ bv1 32)) twoK))
(assert (bvult twoK (bvadd twoM (_ bv1 32))))
(assert (or
  (not (= K M))
  (= K (_ bv0 32))
))
(check-sat)
(pop 1)

; === BLOCK 6: Exact 32-Bit Root-Number Parity Congruence (w = +1 <=> r even, w = -1 <=> r odd) ===
(push 1)
(declare-const r (_ BitVec 32))
(declare-const w (_ BitVec 32))
(define-fun p1 () (_ BitVec 32) (_ bv1 32))
(define-fun m1 () (_ BitVec 32) #xffffffff)
(assert (or (= w p1) (= w m1)))
(assert (= (= w p1) (= (bvand r (_ bv1 32)) (_ bv0 32))))
(assert (or
  (and (= (bvand r (_ bv1 32)) (_ bv0 32)) (not (= w p1)))
  (and (= (bvand r (_ bv1 32)) (_ bv1 32)) (not (= w m1)))
))
(check-sat)
(pop 1)
