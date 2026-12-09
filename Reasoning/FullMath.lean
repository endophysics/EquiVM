/-
Extracted from EquiVM at f40875a43ab59eade03bc515554f459549b16995,
Benchmarks/UniswapV3/Pool/ (original files and line ranges below).
Only the native word arithmetic is retained; source semantics and bytecode
proofs stay in the benchmark. The high-limb proof uses the exported
Reasoning.WordArithmetic complement lemma instead of recomputing the constant.

MIT License

Copyright (c) 2026 Argot Collective, Zoe Paraskevopoulou, Lefteris Lazaropoulos

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Reasoning.WordArithmetic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Reasoning.FullMath

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open scoped Fin.IntCast Fin.CommRing

-- FullMathSource.lean:10–33
def fullMathProduct (a b : UInt256) : Nat := a.toNat * b.toNat

def fullMathValid (a b denominator : UInt256) : Prop :=
  fullMathProduct a b / UInt256.size < denominator.toNat

def fullMathResult (a b denominator : UInt256) : UInt256 :=
  UInt256.ofNat (fullMathProduct a b / denominator.toNat)

theorem fullMath_denominator_pos {a b denominator : UInt256}
    (h : fullMathValid a b denominator) : 0 < denominator.toNat := by
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) h

theorem fullMath_quotient_lt {a b denominator : UInt256}
    (h : fullMathValid a b denominator) :
    fullMathProduct a b / denominator.toNat < UInt256.size := by
  have hd := fullMath_denominator_pos h
  have hp := (Nat.div_lt_iff_lt_mul (by decide : 0 < UInt256.size)).mp h
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  simpa only [Nat.mul_comm] using hp

theorem fullMathResult_toNat {a b denominator : UInt256}
    (h : fullMathValid a b denominator) :
    (fullMathResult a b denominator).toNat = fullMathProduct a b / denominator.toNat :=
  UInt256.toNat_ofNat_of_lt (fullMath_quotient_lt h)

-- ProductLimbs.lean:6–78
-- LIBRARY CANDIDATE: Chinese remainder reconstruction of the high product limb.
theorem nat_crt_limbs {p M : Nat} (hM : 1 < M) (hp : p < (M - 1) * M) :
    (p % M ≤ p % (M - 1) ∧ p % (M - 1) = p % M + p / M) ∨
    (p % (M - 1) < p % M ∧ p % (M - 1) + M = p % M + p / M + 1) := by
  have hh : p / M < M - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hp
  have hl : p % M < M := Nat.mod_lt _ (by omega)
  have hmod : p % (M - 1) = (p % M + p / M) % (M - 1) := by
    have heq : p = (M - 1) * (p / M) + (p % M + p / M) := by
      have := Nat.mod_add_div p M
      have : M = M - 1 + 1 := by omega
      nlinarith [Nat.mul_add (M - 1) (p / M) 1]
    conv_lhs => rw [heq]
    rw [Nat.mul_add_mod_self_left]
  by_cases h : p % M + p / M < M - 1
  · rw [Nat.mod_eq_of_lt h] at hmod
    exact Or.inl ⟨by rw [hmod]; exact Nat.le_add_right _ _, hmod⟩
  · have hs : (p % M + p / M) % (M - 1) = p % M + p / M - (M - 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hs] at hmod
    exact Or.inr ⟨by omega, by omega⟩

theorem mulMod_toNat (a b d : UInt256) (hd : 0 < d.toNat) :
    (UInt256.mulMod a b d).toNat = a.toNat * b.toNat % d.toNat := by
  have hzero : UInt256.eq0 d = false := by
    simp only [UInt256.eq0]
    exact decide_eq_false (fun h ↦ (Nat.ne_of_gt hd) (congrArg Fin.val h))
  rw [UInt256.mulMod, hzero]
  exact UInt256.toNat_ofNat_of_lt (lt_trans (Nat.mod_lt _ hd) d.val.isLt)

def productHigh (a b : UInt256) : UInt256 :=
  let r := UInt256.mulMod a b (UInt256.lnot ⟨0⟩)
  let lo := UInt256.mul a b
  UInt256.sub (UInt256.sub r lo) (UInt256.lt r lo)

theorem productHigh_toNat (a b : UInt256) :
    (productHigh a b).toNat = fullMathProduct a b / UInt256.size := by
  have hmax : (UInt256.lnot ⟨0⟩).toNat = UInt256.size - 1 := u256_lnot_zero_toNat
  have hm : 1 < UInt256.size := by decide
  have ha := a.val.isLt
  have hb := b.val.isLt
  have hp : fullMathProduct a b < (UInt256.size - 1) * UInt256.size := by
    unfold fullMathProduct
    have ha' : a.toNat ≤ UInt256.size - 1 := by exact Nat.le_sub_one_of_lt ha
    have hb' : b.toNat ≤ UInt256.size - 1 := by exact Nat.le_sub_one_of_lt hb
    have := Nat.mul_le_mul ha' hb'
    have hsize : UInt256.size - 1 + 1 = UInt256.size := by omega
    nlinarith
  have hr := mulMod_toNat a b (UInt256.lnot ⟨0⟩) (by rw [hmax]; omega)
  rw [hmax] at hr
  have hl := u256_mul_toNat a b
  change (UInt256.mul a b).toNat = fullMathProduct a b % UInt256.size at hl
  change (UInt256.mulMod a b (UInt256.lnot ⟨0⟩)).toNat =
    fullMathProduct a b % (UInt256.size - 1) at hr
  rcases nat_crt_limbs hm hp with ⟨hle, heq⟩ | ⟨hlt, heq⟩
  · have hc : UInt256.lt (UInt256.mulMod a b (UInt256.lnot ⟨0⟩)) (UInt256.mul a b) = ⟨0⟩ := by
      apply ult_zero
      rw [hr, hl]
      exact hle
    rw [productHigh, hc, usub_toNat (by simp), usub_toNat (by rw [hr, hl]; exact hle), hr, hl]
    change fullMathProduct a b % (UInt256.size - 1) -
      fullMathProduct a b % UInt256.size - 0 = _
    omega
  · have hc : UInt256.lt (UInt256.mulMod a b (UInt256.lnot ⟨0⟩)) (UInt256.mul a b) = ⟨1⟩ := by
      apply ult_one
      rw [hr, hl]
      exact hlt
    have hsub := usub_toNat_underflow
      (a := UInt256.mulMod a b (UInt256.lnot ⟨0⟩)) (b := UInt256.mul a b)
      (by rw [hr, hl]; exact hlt)
    rw [hr, hl] at hsub
    rw [Nat.add_comm UInt256.size, heq, Nat.add_assoc, Nat.add_sub_cancel_left] at hsub
    rw [productHigh, hc, usub_toNat (by rw [hsub]; exact Nat.le_add_left 1 _), hsub]
    exact Nat.add_sub_cancel _ 1

-- LowBit.lean:6–67
-- LIBRARY CANDIDATE: a natural number and its bounded bitwise complement are disjoint.
theorem nat_and_complement {n w : Nat} (h : n < 2 ^ w) :
    (2 ^ w - (n + 1)) &&& n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_succ h]
  simp [Bool.and_assoc]

-- LIBRARY CANDIDATE: isolating the least set bit factors out exactly the power of two.
theorem nat_lowBit_factor (w n : Nat) (hn : 0 < n) (hw : n < 2 ^ w) :
    ∃ k m, k < w ∧ m % 2 = 1 ∧ n = 2 ^ k * m ∧
      (2 ^ w - n) &&& n = 2 ^ k := by
  induction w generalizing n with
  | zero => simp only [pow_zero] at hw; omega
  | succ w ih =>
    have hhalf : n / 2 < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [pow_succ] using hw
    have heq := Nat.mod_add_div n 2
    by_cases heven : n % 2 = 0
    · have hp : 0 < n / 2 := by omega
      obtain ⟨k, m, hk, hm, hfac, hand⟩ := ih (n / 2) hp hhalf
      refine ⟨k + 1, m, by omega, hm, ?_, ?_⟩
      · rw [pow_succ]
        nlinarith
      · have hdiv : (2 ^ (w + 1) - n) / 2 = 2 ^ w - n / 2 := by
          rw [pow_succ]
          omega
        have hmod : ((2 ^ (w + 1) - n) &&& n) % 2 = 0 := by
          have h := Nat.and_mod_two_pow (a := 2 ^ (w + 1) - n) (b := n) (n := 1)
          simpa only [pow_one, heven, Nat.and_zero] using h
        have hdivand : ((2 ^ (w + 1) - n) &&& n) / 2 = 2 ^ k := by
          rw [Nat.and_div_two, hdiv, hand]
        have h := Nat.mod_add_div ((2 ^ (w + 1) - n) &&& n) 2
        calc
          _ = 2 * 2 ^ k := by omega
          _ = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
    · have hodd : n % 2 = 1 := by omega
      refine ⟨0, n, by omega, hodd, by simp, ?_⟩
      have hdiv : (2 ^ (w + 1) - n) / 2 = 2 ^ w - (n / 2 + 1) := by
        rw [pow_succ]
        omega
      have hdivand : ((2 ^ (w + 1) - n) &&& n) / 2 = 0 := by
        rw [Nat.and_div_two, hdiv, nat_and_complement hhalf]
      have hmod : ((2 ^ (w + 1) - n) &&& n) % 2 = 1 := by
        rw [Nat.and_mod_two_eq_one]
        constructor
        · rw [pow_succ]
          omega
        · exact hodd
      have h := Nat.mod_add_div ((2 ^ (w + 1) - n) &&& n) 2
      omega

def wordLowBit (n : UInt256) : UInt256 := UInt256.land (UInt256.sub ⟨0⟩ n) n

theorem wordLowBit_factor (n : UInt256) (hn : 0 < n.toNat) :
    ∃ k m, k < 256 ∧ m % 2 = 1 ∧ n.toNat = 2 ^ k * m ∧
      (wordLowBit n).toNat = 2 ^ k := by
  obtain ⟨k, m, hk, hm, hfac, hand⟩ := nat_lowBit_factor 256 n.toNat hn n.val.isLt
  refine ⟨k, m, hk, hm, hfac, ?_⟩
  rw [wordLowBit, uland_toNat, usub_toNat_underflow (by exact hn)]
  simpa only [Nat.add_zero] using hand

-- DoubleWordArithmetic.lean:6–85
-- LIBRARY CANDIDATE: subtracting a single word from a two-word unsigned integer.
theorem wordPair_sub (hi lo r : UInt256)
    (hr : r.toNat ≤ lo.toNat + UInt256.size * hi.toNat) :
    (UInt256.sub lo r).toNat + UInt256.size *
      (UInt256.sub hi (UInt256.gt r lo)).toNat =
      lo.toNat + UInt256.size * hi.toNat - r.toNat := by
  by_cases h : r.toNat ≤ lo.toNat
  · rw [ugt_zero h, usub_toNat h, usub_toNat (a := hi) (b := ⟨0⟩) (Nat.zero_le _)]
    change lo.toNat - r.toNat + UInt256.size * (hi.toNat - 0) = _
    simp only [Nat.sub_zero]
    omega
  · have hlt : lo.toNat < r.toNat := by omega
    have hp : 0 < hi.toNat := by
      by_contra hn
      have hz : hi.toNat = 0 := by omega
      rw [hz, Nat.mul_zero, Nat.add_zero] at hr
      omega
    rw [ugt_one hlt, usub_toNat_underflow hlt,
      usub_toNat (a := hi) (b := ⟨1⟩) hp]
    change UInt256.size + lo.toNat - r.toNat + UInt256.size * (hi.toNat - 1) = _
    have hh : hi.toNat - 1 + 1 = hi.toNat := by omega
    have hrl : r.toNat < UInt256.size := r.val.isLt
    have hlo : r.toNat ≤ UInt256.size + lo.toNat := by omega
    have hrhs := Nat.sub_add_cancel hr
    have hlhs := Nat.sub_add_cancel hlo
    nlinarith

-- LIBRARY CANDIDATE: the reciprocal scaling used to shift a two-word value right.
theorem word_pow_two_flip (k : Nat) (hk : k < 256) :
    (⟨1⟩ : UInt256) + UInt256.div (UInt256.sub ⟨0⟩ (UInt256.ofNat (2 ^ k)))
      (UInt256.ofNat (2 ^ k)) = UInt256.ofNat (2 ^ (256 - k)) := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have ht := UInt256.toNat_ofNat_of_lt (pow_lt_size hk)
  have hn : UInt256.size = 2 ^ k * 2 ^ (256 - k) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rfl
  have hq : 0 < 2 ^ (256 - k) := Nat.two_pow_pos _
  have hdiv : (UInt256.size - 2 ^ k) / 2 ^ k = 2 ^ (256 - k) - 1 := by
    simpa only [Nat.mul_one, hn, Nat.mul_div_right _ hp] using
      Nat.sub_mul_div UInt256.size (2 ^ k) 1
  apply u256_inj
  rw [uadd_toNat, udiv_toNat, usub_toNat_underflow (by simpa only [ht] using hp), ht]
  change (1 + (UInt256.size + 0 - 2 ^ k) / 2 ^ k) % UInt256.size = _
  rw [Nat.add_zero, hdiv, show 1 + (2 ^ (256 - k) - 1) = 2 ^ (256 - k) by omega]
  rfl

-- LIBRARY CANDIDATE: quotient limbs can be joined with bitwise OR after a power-of-two shift.
theorem wordPair_div_pow_two (hi lo : UInt256) (k : Nat) (hk : k < 256) :
    UInt256.lor (UInt256.div lo (UInt256.ofNat (2 ^ k)))
      (UInt256.mul hi (UInt256.ofNat (2 ^ (256 - k)))) =
      UInt256.ofNat ((lo.toNat + UInt256.size * hi.toNat) / 2 ^ k) := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have ht := UInt256.toNat_ofNat_of_lt (pow_lt_size hk)
  have hN : UInt256.size = 2 ^ (256 - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rfl
  have hlo : lo.toNat / 2 ^ k < 2 ^ (256 - k) := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [← hN]
    exact lo.val.isLt
  have hmul : (UInt256.mul hi (UInt256.ofNat (2 ^ (256 - k)))).toNat =
      (hi.toNat % 2 ^ k) * 2 ^ (256 - k) := by
    rw [u256_mul_toNat]
    change (hi.toNat * (2 ^ (256 - k) % UInt256.size)) % UInt256.size = _
    rw [Nat.mul_mod_mod, hN, Nat.mul_comm (2 ^ (256 - k)), Nat.mul_mod_mul_right]
  apply u256_inj
  rw [u256_lor_toNat, udiv_toNat, ht, hmul, nat_lor_shift_add _ _ _ hlo]
  change (lo.toNat / 2 ^ k + hi.toNat % 2 ^ k * 2 ^ (256 - k)) % UInt256.size =
    ((lo.toNat + UInt256.size * hi.toNat) / 2 ^ k) % UInt256.size
  have hdiv : (lo.toNat + UInt256.size * hi.toNat) / 2 ^ k =
      lo.toNat / 2 ^ k + hi.toNat * 2 ^ (256 - k) := by
    rw [hN]
    have heq : 2 ^ (256 - k) * 2 ^ k * hi.toNat =
        hi.toNat * 2 ^ (256 - k) * 2 ^ k := by ring
    rw [heq, Nat.add_mul_div_right _ _ hp]
  rw [hdiv]
  have hmod : (hi.toNat * 2 ^ (256 - k)) % UInt256.size =
      (hi.toNat % 2 ^ k) * 2 ^ (256 - k) := by
    rw [hN, Nat.mul_comm (2 ^ (256 - k)), Nat.mul_mod_mul_right]
  rw [Nat.add_mod, ← hmod, Nat.mod_mod, ← Nat.add_mod]

-- WordXor.lean:8–12
-- LIBRARY CANDIDATE: natural interpretation of bitwise XOR on EVM words.
theorem wordXor_toNat (a b : UInt256) :
    (UInt256.xor a b).toNat = a.toNat ^^^ b.toNat := by
  change (a.toNat ^^^ b.toNat) % UInt256.size = _
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 256) a.val.isLt b.val.isLt)

-- WordInverse.lean:7–63
-- LIBRARY CANDIDATE: Newton iteration squares the error of a multiplicative inverse.
def inverseNewton {R : Type*} [CommRing R] (d seed : R) : Nat → R
  | 0 => seed
  | n + 1 => let i := inverseNewton d seed n; i * (2 - d * i)

theorem inverseNewton_error {R : Type*} [CommRing R] (d seed : R) (n : Nat) :
    1 - d * inverseNewton d seed n = (1 - d * seed) ^ (2 ^ n) := by
  induction n with
  | zero => simp [inverseNewton]
  | succ n ih =>
    calc
      _ = (1 - d * inverseNewton d seed n) ^ 2 := by simp only [inverseNewton]; ring
      _ = _ := by rw [ih, ← pow_mul, pow_succ]

def wordInverseSeed (d : UInt256) : UInt256 := UInt256.xor ⟨2⟩ (UInt256.mul ⟨3⟩ d)

-- LIBRARY CANDIDATE: the bitwise seed has four correct inverse bits for every odd word.
theorem wordInverseSeed_mod (d : UInt256) (hd : d.toNat % 2 = 1) :
    (d.toNat * (wordInverseSeed d).toNat) % 16 = 1 := by
  have hxor := wordXor_toNat
  have hs : (wordInverseSeed d).toNat % 16 = 2 ^^^ ((3 * (d.toNat % 16)) % 16) := by
    rw [wordInverseSeed, hxor]
    change ((2 : Nat) ^^^ (UInt256.mul ⟨3⟩ d).toNat) % 2 ^ 4 = _
    rw [Nat.xor_mod_two_pow, u256_mul_toNat,
      Nat.mod_mod_of_dvd _ (by decide : 16 ∣ UInt256.size)]
    change 2 ^^^ ((3 * d.toNat) % 16) = _
    rw [Nat.mul_mod]
  rw [Nat.mul_mod, hs]
  have hlt : d.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have ho : (d.toNat % 16) % 2 = 1 := by omega
  generalize d.toNat % 16 = r at *
  interval_cases r <;> omega

def wordInverse (d : UInt256) : UInt256 :=
  ⟨inverseNewton d.val (wordInverseSeed d).val 6⟩

theorem wordInverse_mul (d : UInt256) (hd : d.toNat % 2 = 1) :
    UInt256.mul d (wordInverse d) = ⟨1⟩ := by
  have hs := wordInverseSeed_mod d hd
  have herr : (16 : Int) ∣ 1 - (d.toNat : Int) * (wordInverseSeed d).toNat := by
    apply (Nat.modEq_iff_dvd).mp
    exact hs
  obtain ⟨t, ht⟩ := herr
  have hcast : 1 - d.val * (wordInverseSeed d).val = (16 : Fin UInt256.size) * (t : Fin UInt256.size) := by
    have h := congrArg (fun z : Int ↦ (z : Fin UInt256.size)) ht
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_natCast,
      UInt256.toNat, Fin.cast_val_eq_self, Int.cast_ofNat] using h
  have hz : (1 - d.val * (wordInverseSeed d).val) ^ 64 = 0 := by
    rw [hcast, mul_pow]
    have h16 : (16 : Fin UInt256.size) ^ 64 = 0 := by decide +kernel
    rw [h16, zero_mul]
  have hi := inverseNewton_error d.val (wordInverseSeed d).val 6
  change 1 - d.val * inverseNewton d.val (wordInverseSeed d).val 6 =
    (1 - d.val * (wordInverseSeed d).val) ^ 64 at hi
  rw [hz, sub_eq_zero] at hi
  apply u256_inj
  exact congrArg Fin.val hi.symm

-- FullMathArithmetic.lean:9–78
def fullMathAlgorithm (a b d : UInt256) : UInt256 :=
  let hi := productHigh a b
  let lo := UInt256.mul a b
  let rem := UInt256.mulMod a b d
  let twos := wordLowBit d
  let odd := UInt256.div d twos
  let flip := (⟨1⟩ : UInt256) + UInt256.div (UInt256.sub ⟨0⟩ twos) twos
  UInt256.mul (UInt256.lor (UInt256.div (UInt256.sub lo rem) twos)
    (UInt256.mul (UInt256.sub hi (UInt256.gt rem lo)) flip)) (wordInverse odd)

theorem fullMathAlgorithm_eq (a b d : UInt256) (hv : fullMathValid a b d) :
    fullMathAlgorithm a b d = fullMathResult a b d := by
  have hd := fullMath_denominator_pos hv
  obtain ⟨k, m, hk, hm, hfac, ht⟩ := wordLowBit_factor d hd
  have htwos : wordLowBit d = UInt256.ofNat (2 ^ k) := by
    apply u256_inj
    rw [ht, UInt256.toNat_ofNat_of_lt (pow_lt_size hk)]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hodd : (UInt256.div d (wordLowBit d)).toNat = m := by
    rw [udiv_toNat, ht, hfac, Nat.mul_div_right _ hp]
  have hrem : (UInt256.mulMod a b d).toNat = fullMathProduct a b % d.toNat :=
    mulMod_toNat a b d hd
  have hprod : (UInt256.mul a b).toNat + UInt256.size * (productHigh a b).toNat =
      fullMathProduct a b := by
    rw [productHigh_toNat, u256_mul_toNat]
    exact Nat.mod_add_div _ _
  have hpair := wordPair_sub (productHigh a b) (UInt256.mul a b) (UInt256.mulMod a b d)
    (by rw [hprod, hrem]; exact Nat.mod_le _ _)
  rw [hprod, hrem] at hpair
  have hjoin := wordPair_div_pow_two
    (UInt256.sub (productHigh a b) (UInt256.gt (UInt256.mulMod a b d) (UInt256.mul a b)))
    (UInt256.sub (UInt256.mul a b) (UInt256.mulMod a b d)) k hk
  rw [hpair] at hjoin
  have hdiff : fullMathProduct a b - fullMathProduct a b % d.toNat =
      d.toNat * (fullMathProduct a b / d.toNat) := by
    exact Nat.sub_eq_of_eq_add' (Nat.mod_add_div _ _).symm
  rw [hdiff, hfac, Nat.mul_assoc, Nat.mul_div_right _ hp] at hjoin
  rw [← hfac] at hjoin
  have hoddVal : (UInt256.div d (wordLowBit d)).val = (m : Fin UInt256.size) := by
    rw [← hodd]
    exact (Fin.cast_val_eq_self _).symm
  have hinv := congrArg UInt256.val (wordInverse_mul (UInt256.div d (wordLowBit d))
    (by rw [hodd]; exact hm))
  change (UInt256.div d (wordLowBit d)).val *
    (wordInverse (UInt256.div d (wordLowBit d))).val = 1 at hinv
  dsimp only [fullMathAlgorithm]
  rw [htwos, word_pow_two_flip k hk, hjoin]
  rw [← htwos]
  apply u256_inj
  change (((m * (fullMathProduct a b / d.toNat) : Nat) : Fin UInt256.size) *
    (wordInverse (UInt256.div d (wordLowBit d))).val).val = _
  rw [Nat.cast_mul, ← hoddVal]
  rw [mul_comm (UInt256.div d (wordLowBit d)).val
    (((fullMathProduct a b / d.toNat : Nat) : Fin UInt256.size)), mul_assoc, hinv, mul_one]
  rfl

theorem fullMath_small_eq (a b d : UInt256) (hv : fullMathValid a b d)
    (hh : productHigh a b = ⟨0⟩) :
    UInt256.div (UInt256.mul a b) d = fullMathResult a b d := by
  have hp : fullMathProduct a b < UInt256.size := by
    have hh' := productHigh_toNat a b
    rw [hh] at hh'
    have hq : fullMathProduct a b / UInt256.size < 1 := by
      rw [← hh']; decide
    simpa only [Nat.one_mul] using
      (Nat.div_lt_iff_lt_mul (by decide : 0 < UInt256.size)).mp hq
  apply u256_inj
  rw [udiv_toNat, u256_mul_toNat]
  change fullMathProduct a b % UInt256.size / d.toNat = _
  rw [Nat.mod_eq_of_lt hp, fullMathResult_toNat hv]

section Rounding

attribute [local instance] Classical.propDecidable

-- FullMathRoundSource.lean:10–16
def fullMathRoundValid (a b d : UInt256) : Prop :=
  fullMathValid a b d ∧
    (0 < fullMathProduct a b % d.toNat → (fullMathResult a b d).toNat < UInt256.size - 1)

noncomputable def fullMathRoundResult (a b d : UInt256) : UInt256 :=
  if 0 < fullMathProduct a b % d.toNat then fullMathResult a b d + ⟨1⟩
  else fullMathResult a b d

-- FullMathRoundBounds.lean:6–21
theorem fullMathRoundResult_toNat {a b d : UInt256} (hv : fullMathRoundValid a b d) :
    (fullMathRoundResult a b d).toNat = fullMathProduct a b / d.toNat +
      if 0 < fullMathProduct a b % d.toNat then 1 else 0 := by
  classical
  unfold fullMathRoundResult
  split_ifs with hr
  · have hbound := hv.2 hr
    rw [fullMathResult_toNat hv.1] at hbound
    rw [uadd_toNat, fullMathResult_toNat hv.1]
    change (fullMathProduct a b / d.toNat + 1) % UInt256.size = _
    apply Nat.mod_eq_of_lt
    calc
      fullMathProduct a b / d.toNat + 1 < (UInt256.size - 1) + 1 :=
        Nat.add_lt_add_right hbound 1
      _ = UInt256.size := Nat.sub_add_cancel (by decide)
  · rw [fullMathResult_toNat hv.1, Nat.add_zero]

end Rounding

end Reasoning.FullMath
