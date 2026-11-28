/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import SingleSpectrum.CommonTactics

/-! # Poisson masses in residue classes

Finite character orthogonality and the exponential series give the exact
root-of-unity filter. Its limit is proved for every nonzero modulus. The
construction only needs eventual closeness to the uniform distribution;
it does not need the draft's particular quantitative exponential constant.
-/

@[expose] public section

namespace SingleTuran

open Set Filter Finset
open scoped BigOperators Topology

variable {m : ℕ} [NeZero m]

noncomputable def poissonResidue (a : ZMod m) (t : ℝ) : ℝ :=
  ∑' n : ℕ, if (n : ZMod m) = a then Real.exp (-t) * t ^ n / (n.factorial : ℝ) else 0

noncomputable def poissonResidueFourier (a : ZMod m) (t : ℝ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ k : ZMod m,
    ZMod.stdAddChar (-a * k) * Complex.exp ((t : ℂ) * (ZMod.stdAddChar k - 1))

theorem residue_character_indicator (a : ZMod m) (n : ℕ) :
    (m : ℂ)⁻¹ * (∑ k : ZMod m, ZMod.stdAddChar (((n : ZMod m) - a) * k)) =
      if (n : ZMod m) = a then 1 else 0 := by
  have h := AddChar.sum_mulShift ((n : ZMod m) - a) (ZMod.isPrimitive_stdAddChar m)
  simp_rw [mul_comm _ ((n : ZMod m) - a)] at h
  rw [h]
  simp only [ZMod.card, sub_eq_zero]
  split_ifs <;> simp [NeZero.ne (m : ℂ)]

private theorem character_nat_sub (a k : ZMod m) (n : ℕ) :
    ZMod.stdAddChar (((n : ZMod m) - a) * k) =
      ZMod.stdAddChar (-a * k) * ZMod.stdAddChar k ^ n := by
  rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [neg_mul]
  ring

private theorem hasSum_character_poisson (a k : ZMod m) (t : ℝ) :
    HasSum
      (fun n : ℕ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) *
        ZMod.stdAddChar (((n : ZMod m) - a) * k))
      (ZMod.stdAddChar (-a * k) * Complex.exp ((t : ℂ) * (ZMod.stdAddChar k - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * ZMod.stdAddChar k)).mul_left
    (ZMod.stdAddChar (-a * k) * (Real.exp (-t) : ℂ))
  have htarget :
      (ZMod.stdAddChar (-a * k) * (Real.exp (-t) : ℂ)) *
        NormedSpace.exp ((t : ℂ) * ZMod.stdAddChar k) =
      ZMod.stdAddChar (-a * k) * Complex.exp ((t : ℂ) * (ZMod.stdAddChar k - 1)) := by
    rw [← Complex.exp_eq_exp_ℂ, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [htarget] at h
  convert h using 1
  ext n
  rw [character_nat_sub, mul_pow]
  ring

/-- The exact complex root-of-unity filter, expressed as a convergent series. -/
theorem hasSum_poissonResidue_fourier (a : ZMod m) (t : ℝ) :
    HasSum
      (fun n : ℕ => if (n : ZMod m) = a then
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) else 0)
      (poissonResidueFourier a t) := by
  have h := (hasSum_sum (s := Finset.univ)
    (fun k _ => hasSum_character_poisson a k t)).mul_left (m : ℂ)⁻¹
  convert h using 1
  · ext n
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (m : ℂ)⁻¹,
      mul_assoc, residue_character_indicator]
    split_ifs <;> simp
  · rfl

theorem poissonResidue_eq_fourier_re (a : ZMod m) (t : ℝ) :
    poissonResidue a t = (poissonResidueFourier a t).re := by
  have h := Complex.reCLM.hasSum (hasSum_poissonResidue_fourier a t)
  have heq : (fun n : ℕ =>
      (if (n : ZMod m) = a then
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) else 0).re) =
      (fun n : ℕ => if (n : ZMod m) = a then
        Real.exp (-t) * t ^ n / (n.factorial : ℝ) else 0) := by
    ext n
    split_ifs
    · simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    · rfl
  simp only [Complex.reCLM_apply] at h
  rw [heq] at h
  exact h.tsum_eq

theorem stdAddChar_re_lt_one {k : ZMod m} (hk : k ≠ 0) :
    (ZMod.stdAddChar k).re < 1 := by
  have hnorm : ‖ZMod.stdAddChar k‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact (ZMod.toCircle k).norm_coe
  have hle : (ZMod.stdAddChar k).re ≤ 1 := by
    simpa only [hnorm] using Complex.re_le_norm (ZMod.stdAddChar k)
  by_contra h
  have hre : (ZMod.stdAddChar k).re = 1 := le_antisymm hle (le_of_not_gt h)
  have him : (ZMod.stdAddChar k).im = 0 := by
    have hs := Complex.sq_norm_sub_sq_re (ZMod.stdAddChar k)
    rw [hnorm, hre] at hs
    nlinarith [sq_nonneg (ZMod.stdAddChar k).im]
  have hone : ZMod.stdAddChar k = (1 : ℂ) := by
    apply Complex.ext <;> simp [hre, him]
  apply hk
  apply ZMod.injective_stdAddChar
  simpa using hone

theorem tendsto_complex_exp_real_mul {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun t : ℝ => Complex.exp ((t : ℂ) * c)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hc)

/-- The Fourier formula tends to the uniform mass on the cyclic group. -/
theorem tendsto_poissonResidueFourier (a : ZMod m) :
    Tendsto (poissonResidueFourier a) atTop (𝓝 ((m : ℂ)⁻¹)) := by
  have hterm : ∀ k : ZMod m,
      Tendsto
        (fun t : ℝ => ZMod.stdAddChar (-a * k) *
          Complex.exp ((t : ℂ) * (ZMod.stdAddChar k - 1)))
        atTop (𝓝 (if k = 0 then (1 : ℂ) else 0)) := by
    intro k
    by_cases hk : k = 0
    · subst k
      simpa using (tendsto_const_nhds (x := (1 : ℂ)))
    · have hneg : (ZMod.stdAddChar k - 1).re < 0 := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith [stdAddChar_re_lt_one hk]
      simpa only [hk, ite_false, mul_zero] using
        (tendsto_complex_exp_real_mul hneg).const_mul (ZMod.stdAddChar (-a * k))
  have hsum := tendsto_finsetSum Finset.univ (fun k _ => hterm k)
  have h := hsum.const_mul (m : ℂ)⁻¹
  unfold poissonResidueFourier
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] using h

/-- Every Poisson residue mass tends to `1/m` as the mean tends to infinity. -/
theorem tendsto_poissonResidue (a : ZMod m) :
    Tendsto (poissonResidue a) atTop (𝓝 ((m : ℝ)⁻¹)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_poissonResidueFourier a)
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re] at h
  simpa only [Function.comp_def, ← poissonResidue_eq_fourier_re] using h

/-- The mass of any fixed set of residues tends to its relative size. -/
theorem tendsto_sum_poissonResidue (B : Finset (ZMod m)) :
    Tendsto (fun t : ℝ => ∑ a ∈ B, poissonResidue a t)
      atTop (𝓝 ((B.card : ℝ) / (m : ℝ))) := by
  have h := tendsto_finsetSum B (fun a _ => tendsto_poissonResidue a)
  simpa [div_eq_mul_inv] using h

end SingleTuran
