/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.PoissonProfile
public import SingleTuran.BinomialPoisson
public import SingleTuran.PoissonResidues
public import SingleTuran.CountSets

/-! # Choosing a finite residue profile

This file connects finite real Poisson profiles to the residue-class series.
All cutoffs are chosen before the uniformity tends to infinity.
-/

@[expose] public section

namespace SingleTuran

open Set Filter Finset
open scoped BigOperators Topology

variable {m : ℕ} [NeZero m]

theorem summable_poissonResidue_terms (a : ZMod m) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun j : ℕ => if (j : ZMod m) = a then poissonWeight j t else 0) := by
  apply (hasSum_poissonWeight t).summable.of_nonneg_of_le
  · intro j
    split_ifs
    · exact poissonWeight_nonneg j ht
    · exact le_rfl
  · intro j
    split_ifs
    · exact le_rfl
    · exact poissonWeight_nonneg j ht

theorem hasSum_poissonResidues (B : Finset (ZMod m)) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun j : ℕ => if (j : ZMod m) ∈ B then poissonWeight j t else 0)
      (∑ a ∈ B, poissonResidue a t) := by
  have h := hasSum_sum (s := B) (fun a _ => (summable_poissonResidue_terms a ht).hasSum)
  convert h using 1
  · ext j
    simp
  · rfl

theorem poissonProfile_le_residues (E : Finset ℕ) (B : Finset (ZMod m))
    (hE : ∀ j ∈ E, (j : ZMod m) ∈ B) {t : ℝ} (ht : 0 ≤ t) :
    poissonProfile E t ≤ ∑ a ∈ B, poissonResidue a t := by
  have hs := hasSum_poissonResidues B ht
  have hsum := hs.summable.sum_le_tsum E (fun j _ => by
    split_ifs
    · exact poissonWeight_nonneg j ht
    · exact le_rfl)
  rw [hs.tsum_eq] at hsum
  have heq : (∑ j ∈ E, if (j : ZMod m) ∈ B then poissonWeight j t else 0) =
      poissonProfile E t := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [if_pos (hE j hj)]
  rw [heq] at hsum
  exact hsum

/-- The finite initial segment of a collection of residue classes. -/
def residuePrefix (B : Finset (ZMod m)) (N : ℕ) : Finset ℕ :=
  (range N).filter (fun j => (j : ZMod m) ∈ B)

/-- A finite window of a collection of residue classes. -/
def residueWindow (B : Finset (ZMod m)) (lower upper : ℕ) : Finset ℕ :=
  (Finset.Icc lower upper).filter (fun j => (j : ZMod m) ∈ B)

theorem tendsto_poissonProfile_prefix (B : Finset (ZMod m)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => poissonProfile (residuePrefix B N) t) atTop
      (𝓝 (∑ a ∈ B, poissonResidue a t)) := by
  simpa only [poissonProfile, residuePrefix, Finset.sum_filter] using
    (hasSum_poissonResidues B ht).tendsto_sum_nat

theorem poissonProfile_mono {E F : Finset ℕ} (hEF : E ⊆ F)
    {t : ℝ} (ht : 0 ≤ t) : poissonProfile E t ≤ poissonProfile F t :=
  Finset.sum_le_sum_of_subset_of_nonneg hEF (fun j _ _ => poissonWeight_nonneg j ht)

theorem poissonProfile_prefix_le_low_add_window (B : Finset (ZMod m))
    (lower N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    poissonProfile (residuePrefix B N) t ≤
      poissonProfile (residuePrefix B lower) t +
        poissonProfile (residueWindow B lower (max lower N)) t := by
  have hsub : residuePrefix B N ⊆
      residuePrefix B lower ∪ residueWindow B lower (max lower N) := by
    intro j hj
    obtain ⟨hjN, hjB⟩ := mem_filter.mp hj
    by_cases hjl : j < lower
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hjl, hjB⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, (mem_range.mp hjN).le.trans (le_max_right _ _)⟩, hjB⟩)
  have hdisj : Disjoint (residuePrefix B lower)
      (residueWindow B lower (max lower N)) := by
    apply Finset.disjoint_left.mpr
    intro j hjl hjw
    have h₁ := mem_range.mp (mem_filter.mp hjl).1
    have h₂ := (mem_Icc.mp (mem_filter.mp hjw).1).1
    omega
  have h := poissonProfile_mono hsub ht
  simpa only [poissonProfile, sum_union hdisj] using h

/-- Any target below the limiting residue density can be attained in a finite
window, even after an arbitrary initial segment is discarded. -/
theorem exists_poisson_window_above (B : Finset (ZMod m)) (lower : ℕ)
    {β v : ℝ} (hβ : 0 < β) (hmargin : v < β * ((B.card : ℝ) / (m : ℝ))) :
    ∃ upper : ℕ, lower ≤ upper ∧ ∃ t : ℝ, 0 ≤ t ∧
      v < β * poissonProfile (residueWindow B lower upper) t := by
  have hlim := ((tendsto_sum_poissonResidue B).sub
    (tendsto_poissonProfile_atTop (residuePrefix B lower))).const_mul β
  have hevent : ∀ᶠ t : ℝ in atTop,
      v < β * ((∑ a ∈ B, poissonResidue a t) - poissonProfile (residuePrefix B lower) t) := by
    exact (tendsto_order.1 (by simpa only [sub_zero] using hlim)).1 v hmargin
  obtain ⟨t, ht0, htv⟩ := (eventually_ge_atTop (0 : ℝ) |>.and hevent).exists
  have hlimN := ((tendsto_poissonProfile_prefix B ht0).sub_const
    (poissonProfile (residuePrefix B lower) t)).const_mul β
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hlimN).1 v htv).exists
  refine ⟨max lower N, le_max_left _ _, t, ht0, ?_⟩
  have hbound := poissonProfile_prefix_le_low_add_window B lower N ht0
  have hmul := mul_le_mul_of_nonneg_left hbound hβ.le
  nlinarith

/-- Combining a first-moment bound at small means with a residue bound at
large means gives a bound uniform over every finite count set. -/
theorem poissonMaximum_le_of_cutoff (E : Finset ℕ) (B : Finset (ZMod m))
    {lower : ℕ} (hlower : 0 < lower)
    (hEmin : ∀ j ∈ E, lower ≤ j) (hEres : ∀ j ∈ E, (j : ZMod m) ∈ B)
    {T C : ℝ} (hlow : T / (lower : ℝ) ≤ C)
    (hhigh : ∀ t : ℝ, T ≤ t → (∑ a ∈ B, poissonResidue a t) ≤ C) :
    poissonMaximum E ≤ C := by
  apply poissonMaximum_le
  intro t ht
  rcases le_total t T with htT | hTt
  · exact (poissonProfile_le_mean_div E hlower hEmin ht).trans
      ((div_le_div_of_nonneg_right htT (Nat.cast_nonneg _)).trans hlow)
  · exact (poissonProfile_le_residues E B hEres ht).trans (hhigh t hTt)

private theorem mem_residues_zero_two_four (j : ℕ) :
    (j : ZMod 8) ∈ ({0, 2, 4} : Finset (ZMod 8)) ↔
      j % 8 = 0 ∨ j % 8 = 2 ∨ j % 8 = 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  change ((j : ZMod 8) = ((0 : ℕ) : ZMod 8) ∨
    (j : ZMod 8) = ((2 : ℕ) : ZMod 8) ∨ (j : ZMod 8) = ((4 : ℕ) : ZMod 8)) ↔ _
  rw [ZMod.natCast_eq_natCast_iff' j 0 8,
    ZMod.natCast_eq_natCast_iff' j 2 8, ZMod.natCast_eq_natCast_iff' j 4 8]

private theorem mem_residues_one_three (j : ℕ) :
    (j : ZMod 8) ∈ ({1, 3} : Finset (ZMod 8)) ↔ j % 8 = 1 ∨ j % 8 = 3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  change ((j : ZMod 8) = ((1 : ℕ) : ZMod 8) ∨
    (j : ZMod 8) = ((3 : ℕ) : ZMod 8)) ↔ _
  rw [ZMod.natCast_eq_natCast_iff' j 1 8, ZMod.natCast_eq_natCast_iff' j 3 8]

private theorem mem_residue_two (j : ℕ) :
    (j : ZMod 8) ∈ ({2} : Finset (ZMod 8)) ↔ j % 8 = 2 := by
  simp only [Finset.mem_singleton]
  change (j : ZMod 8) = ((2 : ℕ) : ZMod 8) ↔ _
  rw [ZMod.natCast_eq_natCast_iff' j 2 8]

theorem residueWindow_eq_residueProfile (lower upper : ℕ) :
    residueWindow ({0, 2, 4} : Finset (ZMod 8)) lower upper = residueProfile lower upper := by
  ext j
  simp only [residueWindow, Finset.mem_filter, Finset.mem_Icc,
    mem_residues_zero_two_four, mem_residueProfile]
  tauto

/-- One lower cutoff controls both erosions for every choice of the upper cutoff. -/
theorem exists_lower_uniform_erosion_bounds {σ : ℝ} (hσ : (1 : ℝ) / 4 < σ)
    (lower₀ : ℕ) :
    ∃ lower : ℕ, lower₀ ≤ lower ∧ 8 ≤ lower ∧ ∀ upper : ℕ,
      poissonMaximum (erosionOne (residueProfile lower upper)) < σ ∧
      poissonMaximum (erosionTwo (residueProfile lower upper)) < σ := by
  let ε := (σ - 1 / 4) / 2
  let C := (1 : ℝ) / 4 + ε
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hC : C < σ := by dsimp [C, ε]; linarith
  have hlim₁ := tendsto_sum_poissonResidue ({1, 3} : Finset (ZMod 8))
  have hlim₂ := tendsto_sum_poissonResidue ({2} : Finset (ZMod 8))
  have hcard13 : ({1, 3} : Finset (ZMod 8)).card = 2 := by decide
  have hcard₁ : ((({1, 3} : Finset (ZMod 8)).card : ℝ) / 8) = 1 / 4 := by
    norm_num [hcard13]
  have hcard₂ : ((({2} : Finset (ZMod 8)).card : ℝ) / 8) = 1 / 8 := by norm_num
  norm_num only [Nat.cast_ofNat] at hlim₁ hlim₂
  rw [hcard₁] at hlim₁
  rw [hcard₂] at hlim₂
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_order.1 hlim₁).2 C (by dsimp [C]; linarith))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((tendsto_order.1 hlim₂).2 C (by dsimp [C]; linarith))
  let T := max (0 : ℝ) (max T₁ T₂)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / ε)
  let lower := max 8 (max lower₀ N)
  have hlower₀ : lower₀ ≤ lower := (le_max_left _ _).trans (le_max_right _ _)
  have hlower8 : 8 ≤ lower := le_max_left _ _
  have hlower : 0 < lower := by omega
  have hlower' : (0 : ℝ) < lower := by exact_mod_cast hlower
  have hNlower : (N : ℝ) ≤ lower := by
    exact_mod_cast ((le_max_right lower₀ N).trans (le_max_right 8 (max lower₀ N)))
  have hTlow : T / (lower : ℝ) ≤ C := by
    have h := (div_lt_iff₀ hε).mp (hN.trans_le hNlower)
    have h' : T / (lower : ℝ) < ε := (div_lt_iff₀ hlower').mpr (by nlinarith)
    dsimp [C]
    linarith
  refine ⟨lower, hlower₀, hlower8, ?_⟩
  intro upper
  constructor
  · apply lt_of_le_of_lt ?_ hC
    refine poissonMaximum_le_of_cutoff _ ({1, 3} : Finset (ZMod 8)) hlower ?_ ?_ hTlow ?_
    · intro j hj
      have h := (erosionOne_residueProfile hj).1
      omega
    · intro j hj
      exact (mem_residues_one_three j).mpr (erosionOne_residueProfile hj).2.2
    · intro t ht
      exact (hT₁ t ((le_max_left T₁ T₂).trans ((le_max_right 0 (max T₁ T₂)).trans ht))).le
  · apply lt_of_le_of_lt ?_ hC
    refine poissonMaximum_le_of_cutoff _ ({2} : Finset (ZMod 8)) hlower ?_ ?_ hTlow ?_
    · intro j hj
      have h := (erosionTwo_residueProfile hj).1
      omega
    · intro j hj
      exact (mem_residue_two j).mpr (erosionTwo_residueProfile hj).2.2
    · intro t ht
      exact (hT₂ t ((le_max_right T₁ T₂).trans ((le_max_right 0 (max T₁ T₂)).trans ht))).le

/-- The finite profile used to pass the `1/e` barrier. The lower cutoff can
be made arbitrarily large, while both erosions remain uniformly small. -/
theorem exists_residueProfile_past_barrier {σ : ℝ} (hσ : (1 : ℝ) / 4 < σ)
    (lower₀ : ℕ) :
    ∃ lower upper : ℕ, lower₀ ≤ lower ∧ 8 ≤ lower ∧ lower < upper ∧
      poissonMaximum (erosionOne (residueProfile lower upper)) < σ ∧
      poissonMaximum (erosionTwo (residueProfile lower upper)) < σ ∧
      ∃ t : ℝ, 0 ≤ t ∧ (37 : ℝ) / 100 <
        (99 : ℝ) / 100 * poissonProfile (residueProfile lower upper) t := by
  obtain ⟨lower, hlower₀, hlower8, herosion⟩ := exists_lower_uniform_erosion_bounds hσ lower₀
  obtain ⟨upper, hupper, t, ht, hvalue⟩ :=
    exists_poisson_window_above ({0, 2, 4} : Finset (ZMod 8)) lower
      (β := (99 : ℝ) / 100) (v := (37 : ℝ) / 100) (by norm_num) (by
        have hc : ({0, 2, 4} : Finset (ZMod 8)).card = 3 := by decide
        norm_num [hc])
  rw [residueWindow_eq_residueProfile] at hvalue
  have hmono : residueProfile lower upper ⊆ residueProfile lower (upper + 1) := by
    intro j hj
    obtain ⟨hl, hu, hr⟩ := mem_residueProfile.mp hj
    exact mem_residueProfile.mpr ⟨hl, by omega, hr⟩
  refine ⟨lower, upper + 1, hlower₀, hlower8, by omega,
    (herosion (upper + 1)).1, (herosion (upper + 1)).2, t, ht, ?_⟩
  exact hvalue.trans_le (mul_le_mul_of_nonneg_left (poissonProfile_mono hmono ht) (by norm_num))

/-- The same one finite profile has the required binomial margins for every
sufficiently large uniformity. -/
theorem exists_fixed_residueProfile_binomial {σ : ℝ} (hσ : (1 : ℝ) / 4 < σ)
    (lower₀ : ℕ) :
    ∃ lower upper : ℕ, lower₀ ≤ lower ∧ 8 ≤ lower ∧ lower < upper ∧
      ∀ᶠ r : ℕ in atTop,
        kappa r (erosionOne (residueProfile lower upper)) < σ ∧
        kappa r (erosionTwo (residueProfile lower upper)) < σ ∧
        (37 : ℝ) / 100 < (99 : ℝ) / 100 * kappa r (residueProfile lower upper) := by
  obtain ⟨lower, upper, hlower₀, hlower8, hlu, hE₁, hE₂, t, ht, hvalue⟩ :=
    exists_residueProfile_past_barrier hσ lower₀
  refine ⟨lower, upper, hlower₀, hlower8, hlu, ?_⟩
  have h₁ := (tendsto_kappa_poissonMaximum (erosionOne (residueProfile lower upper))).eventually
    (Iio_mem_nhds hE₁)
  have h₂ := (tendsto_kappa_poissonMaximum (erosionTwo (residueProfile lower upper))).eventually
    (Iio_mem_nhds hE₂)
  have hmax : (37 : ℝ) / 100 < (99 : ℝ) / 100 * poissonMaximum (residueProfile lower upper) :=
    hvalue.trans_le (mul_le_mul_of_nonneg_left (poissonProfile_le_maximum _ ht) (by norm_num))
  have h₃ := ((tendsto_kappa_poissonMaximum (residueProfile lower upper)).const_mul
    ((99 : ℝ) / 100)).eventually (Ioi_mem_nhds hmax)
  filter_upwards [h₁, h₂, h₃] with r hr₁ hr₂ hr₃
  exact ⟨hr₁, hr₂, hr₃⟩

/-- For every target below `1/3`, a coefficient strictly below one still
leaves a strict margin below the limiting residue density. -/
theorem exists_third_coefficient {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 ((1 : ℝ) / 3)) :
    ∃ β : ℝ, β ∈ Set.Ioo 0 1 ∧ ρ < β / 3 := by
  refine ⟨(1 + 3 * ρ) / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith [hρ.1, hρ.2]

/-- The fixed separated profile from Section 5. A lower cutoff can be
prescribed after the coefficient has been chosen. -/
theorem exists_separated_third_profile (lower : ℕ) {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) (hmargin : ρ < β / 3) :
    ∃ J : Finset ℕ, J.Nonempty ∧
      (∀ j ∈ J, lower ≤ j) ∧
      (∀ a ∈ J, ∀ b ∈ J, a < b → a + 3 ≤ b) ∧
      ∀ᶠ r : ℕ in atTop, ρ < β * kappa r J := by
  obtain ⟨upper, hupper, t, ht, hvalue⟩ :=
    exists_poisson_window_above ({0} : Finset (ZMod 3)) lower hβ
      (v := ρ) (by simpa [div_eq_mul_inv] using hmargin)
  let J := residueWindow ({0} : Finset (ZMod 3)) lower upper
  have hJ : J.Nonempty := by
    by_contra hn
    have hempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change ρ < β * poissonProfile J t at hvalue
    simp only [hempty, poissonProfile, sum_empty, mul_zero] at hvalue
    linarith
  have hmin : ∀ j ∈ J, lower ≤ j := fun j hj => (mem_Icc.mp (mem_filter.mp hj).1).1
  have hmod : ∀ j ∈ J, j % 3 = 0 := by
    intro j hj
    have hcast : (j : ZMod 3) = ((0 : ℕ) : ZMod 3) := by
      simpa using (mem_filter.mp hj).2
    simpa only [Nat.zero_mod] using (ZMod.natCast_eq_natCast_iff' j 0 3).mp hcast
  refine ⟨J, hJ, hmin, ?_, ?_⟩
  · intro a ha b hb hab
    have h₁ := hmod a ha
    have h₂ := hmod b hb
    omega
  · have hmax : ρ < β * poissonMaximum J :=
      hvalue.trans_le (mul_le_mul_of_nonneg_left (poissonProfile_le_maximum J ht) hβ.le)
    exact ((tendsto_kappa_poissonMaximum J).const_mul β).eventually (Ioi_mem_nhds hmax)

end SingleTuran
