/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.Simplex
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Two-part profile maxima

The variable `p` is the mass of the A part (the manuscript writes `1-x`).
The definitions are literal maxima of the finite binomial polynomial.  In
particular, no existence or continuity of an optimizer is assumed.
-/

@[expose] public section

namespace SingleTuran

open scoped BigOperators Topology
open Set Filter

def binomialWeight (r d : ℕ) (p : ℝ) : ℝ :=
  (r.choose d : ℝ) * p ^ d * (1 - p) ^ (r - d)

theorem binomialWeight_nonneg (r d : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ binomialWeight r d p := by
  unfold binomialWeight
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

theorem sum_binomialWeight (r : ℕ) (p : ℝ) :
    ∑ d ∈ Finset.range (r + 1), binomialWeight r d p = 1 := by
  have h := add_pow p (1 - p) r
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro d _
  unfold binomialWeight
  ring

theorem sum_binomialWeight_le_one (r : ℕ) (J : Finset ℕ)
    (hJ : ∀ d ∈ J, d ≤ r) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (∑ d ∈ J, binomialWeight r d p) ≤ 1 := by
  rw [← sum_binomialWeight r p]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hJ d hd))
  · intro d _ _
    exact binomialWeight_nonneg r d hp

theorem binomialWeight_le_one (r d : ℕ) (hd : d ≤ r) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : binomialWeight r d p ≤ 1 := by
  simpa using sum_binomialWeight_le_one r {d} (by simpa) hp

def profilePolynomial (r : ℕ) (J : Finset ℕ) (b : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ d ∈ J, b d * binomialWeight r d p

noncomputable def profileMaximum (r : ℕ) (J : Finset ℕ) (b : ℕ → ℝ) : ℝ :=
  sSup (profilePolynomial r J b '' Icc (0 : ℝ) 1)

noncomputable def kappa (r : ℕ) (J : Finset ℕ) : ℝ :=
  profileMaximum r J (fun _ => 1)

theorem continuous_profilePolynomial (r : ℕ) (J : Finset ℕ) (b : ℕ → ℝ) :
    Continuous (profilePolynomial r J b) := by
  unfold profilePolynomial binomialWeight
  fun_prop

theorem profileMaximum_attained (r : ℕ) (J : Finset ℕ) (b : ℕ → ℝ) :
    ∃ p ∈ Icc (0 : ℝ) 1, profilePolynomial r J b p = profileMaximum r J b := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hc : ContinuousOn (profilePolynomial r J b) (Icc (0 : ℝ) 1) :=
    (continuous_profilePolynomial r J b).continuousOn
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove ⟨p, hp, rfl⟩
  · exact csSup_le (hne.image _) (by
      rintro _ ⟨q, hq, rfl⟩
      exact hmax hq)

theorem profilePolynomial_le_maximum (r : ℕ) (J : Finset ℕ) (b : ℕ → ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    profilePolynomial r J b p ≤ profileMaximum r J b := by
  exact le_csSup
    (isCompact_Icc.image_of_continuousOn
      (continuous_profilePolynomial r J b).continuousOn).bddAbove ⟨p, hp, rfl⟩

theorem profileMaximum_le {r : ℕ} {J : Finset ℕ} {b : ℕ → ℝ} {z : ℝ}
    (hz : ∀ p ∈ Icc (0 : ℝ) 1, profilePolynomial r J b p ≤ z) :
    profileMaximum r J b ≤ z := by
  obtain ⟨p, hp, hmax⟩ := profileMaximum_attained r J b
  rw [← hmax]
  exact hz p hp

theorem profileMaximum_nonneg {r : ℕ} {J : Finset ℕ} {b : ℕ → ℝ}
    (hb : ∀ d ∈ J, 0 ≤ b d) : 0 ≤ profileMaximum r J b := by
  refine le_trans ?_ (profilePolynomial_le_maximum r J b (p := 0) (by norm_num))
  exact Finset.sum_nonneg (fun d hd => mul_nonneg (hb d hd)
    (binomialWeight_nonneg r d (by norm_num)))

theorem profileMaximum_mono {r : ℕ} {J : Finset ℕ} {b c : ℕ → ℝ}
    (hbc : ∀ d ∈ J, b d ≤ c d) : profileMaximum r J b ≤ profileMaximum r J c := by
  apply profileMaximum_le
  intro p hp
  refine le_trans ?_ (profilePolynomial_le_maximum r J c hp)
  apply Finset.sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_right (hbc d hd) (binomialWeight_nonneg r d hp)

theorem profileMaximum_mul (r : ℕ) (J : Finset ℕ) (b : ℕ → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    profileMaximum r J (fun d => c * b d) = c * profileMaximum r J b := by
  have hpoly : ∀ p, profilePolynomial r J (fun d => c * b d) p =
      c * profilePolynomial r J b p := by
    intro p
    simp only [profilePolynomial, ← Finset.mul_sum, mul_assoc]
  apply le_antisymm
  · apply profileMaximum_le
    intro p hp
    rw [hpoly]
    exact mul_le_mul_of_nonneg_left (profilePolynomial_le_maximum r J b hp) hc
  · obtain ⟨p, hp, hmax⟩ := profileMaximum_attained r J b
    rw [← hmax, ← hpoly]
    exact profilePolynomial_le_maximum r J (fun d => c * b d) hp

theorem profileMaximum_constant (r : ℕ) (J : Finset ℕ) {c : ℝ} (hc : 0 ≤ c) :
    profileMaximum r J (fun _ => c) = c * kappa r J := by
  simpa only [mul_one, kappa] using profileMaximum_mul r J (fun _ => 1) hc

theorem kappa_mem_unitInterval (r : ℕ) (J : Finset ℕ)
    (hJ : ∀ d ∈ J, d ≤ r) : kappa r J ∈ Icc (0 : ℝ) 1 := by
  refine ⟨profileMaximum_nonneg (by intros; norm_num), ?_⟩
  apply profileMaximum_le
  intro p hp
  simpa only [profilePolynomial, one_mul] using sum_binomialWeight_le_one r J hJ hp

theorem profilePolynomial_sub_le (r : ℕ) (J : Finset ℕ) (b c : ℕ → ℝ)
    (hJ : ∀ d ∈ J, d ≤ r) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    profilePolynomial r J b p - profilePolynomial r J c p ≤
      ∑ d ∈ J, |b d - c d| := by
  simp only [profilePolynomial, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have h₀ := binomialWeight_nonneg r d hp
  have h₁ := binomialWeight_le_one r d (hJ d hd) hp
  calc
    b d * binomialWeight r d p - c d * binomialWeight r d p =
        (b d - c d) * binomialWeight r d p := by ring
    _ ≤ |b d - c d| * binomialWeight r d p :=
      mul_le_mul_of_nonneg_right (le_abs_self _) h₀
    _ ≤ |b d - c d| := mul_le_of_le_one_right (abs_nonneg _) h₁

theorem profileMaximum_sub_le (r : ℕ) (J : Finset ℕ) (b c : ℕ → ℝ)
    (hJ : ∀ d ∈ J, d ≤ r) :
    profileMaximum r J b - profileMaximum r J c ≤ ∑ d ∈ J, |b d - c d| := by
  obtain ⟨p, hp, hmax⟩ := profileMaximum_attained r J b
  have hpoint := profilePolynomial_sub_le r J b c hJ hp
  have hbound := profilePolynomial_le_maximum r J c hp
  rw [hmax] at hpoint
  linarith

theorem abs_profileMaximum_sub_le (r : ℕ) (J : Finset ℕ) (b c : ℕ → ℝ)
    (hJ : ∀ d ∈ J, d ≤ r) :
    |profileMaximum r J b - profileMaximum r J c| ≤ ∑ d ∈ J, |b d - c d| := by
  apply abs_le.mpr
  constructor
  · have h := profileMaximum_sub_le r J c b hJ
    simp_rw [abs_sub_comm (c _)] at h
    linarith
  · exact profileMaximum_sub_le r J b c hJ

theorem tendsto_profileMaximum {A : Type*} {l : Filter A}
    (r : ℕ) (J : Finset ℕ) (hJ : ∀ d ∈ J, d ≤ r)
    (b : A → ℕ → ℝ) (c : ℕ → ℝ)
    (hc : ∀ d ∈ J, Tendsto (fun a => b a d) l (𝓝 (c d))) :
    Tendsto (fun a => profileMaximum r J (b a)) l (𝓝 (profileMaximum r J c)) := by
  have hsum : Tendsto (fun a => ∑ d ∈ J, |b a d - c d|) l (𝓝 0) := by
    have hd : ∀ d ∈ J, Tendsto (fun a => |b a d - c d|) l (𝓝 0) := by
      intro d hd
      simpa only [sub_self, abs_zero] using
        ((hc d hd).sub (tendsto_const_nhds (x := c d))).abs
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum J hd
  have hz : Tendsto (fun a => |profileMaximum r J (b a) - profileMaximum r J c|) l (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun a => abs_profileMaximum_sub_le r J (b a) c hJ) hsum
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hz)

end SingleTuran
