/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantBCProfile
public import SingleTuran.FinitePropagation
public import SingleTuran.PoissonProfileChoice
public import SingleTuran.FiniteThreshold
public import SingleTuran.AlphaAnalysis

/-! # Passing from fixed coefficient intervals to spectrum intervals

The count set and all collision bounds are chosen before the ambient
uniformity tends to infinity. The separated profile reaches each endpoint
below one third. The fixed even profile then reaches `37/100`.
-/

@[expose] public section

namespace SingleTuran

open Set Finset Filter SingleSpectrum
open scoped Topology

theorem choose_common_bc_classes {d₀ : ℕ}
    (hprop : ∀ d : ℕ, d₀ ≤ d → ∀ b : ℝ, b < 1 → HasBCInterval d (alpha d) b)
    (J : Finset ℕ) {a b : ℝ} (hb : b < 1)
    (hmin : ∀ d ∈ J, d₀ ≤ d) (halpha : ∀ d ∈ J, alpha d ≤ a) :
    ∃ L D : J → ℕ, ∀ d : J, Icc a b ⊆ bcClosure d.val (L d) (D d) := by
  classical
  have hclasses : ∀ d : J, ∃ L D : ℕ, Icc (alpha d.val) b ⊆ bcClosure d.val L D :=
    fun d => hprop d.val (hmin d.val d.property) b hb
  choose L D hclass using hclasses
  refine ⟨L, D, ?_⟩
  intro d x hx
  exact hclass d ⟨(halpha d.val d.property).trans hx.1, hx.2⟩

theorem eventually_collision_bounds (J : Finset ℕ) (L D : J → ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ d : J, collisionBound d.val (L d) (D d) ≤ r := by
  apply Filter.eventually_all.mpr
  intro d
  exact eventually_ge_atTop _

/-- Section 5: every fixed endpoint below one third is covered in all
sufficiently large uniformities. -/
theorem eventually_interval_below_third_of_propagation {d₀ : ℕ} (hd₀ : 3 ≤ d₀)
    (hprop : ∀ d : ℕ, d₀ ≤ d → ∀ b : ℝ, b < 1 → HasBCInterval d (alpha d) b)
    (hinit : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop,
      Icc (alpha r) δ ⊆ closedSingleTuranSpectrum r)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ((1 : ℝ) / 3)) :
    ∀ᶠ r : ℕ in atTop, Icc (alpha r) ρ ⊆ closedSingleTuranSpectrum r := by
  classical
  obtain ⟨δ, hδ, hinit⟩ := hinit
  obtain ⟨β, hβ, hmargin⟩ := exists_third_coefficient hρ
  let a := min δ β / 2
  have ha : 0 < a := div_pos (lt_min hδ hβ.1) (by norm_num)
  have haδ : a ≤ δ := by
    have hmin := min_le_left δ β
    have hmin0 : 0 < min δ β := lt_min hδ hβ.1
    dsimp [a]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_alpha_lt ha)
  let lower := max d₀ N
  obtain ⟨J, hJne, hJmin, hsep, hupper⟩ :=
    exists_separated_third_profile lower hβ.1 hρ.1 hmargin
  have hJd₀ : ∀ d ∈ J, d₀ ≤ d := by
    intro d hd
    exact (le_max_left _ _).trans (hJmin d hd)
  have hJa : ∀ d ∈ J, alpha d ≤ a := by
    intro d hd
    exact (hN d ((le_max_right _ _).trans (hJmin d hd))).le
  obtain ⟨L, D, hclass⟩ := choose_common_bc_classes hprop J hβ.2 hJd₀ hJa
  filter_upwards [hinit, hupper, eventually_ge_atTop 3,
    eventually_ge_atTop (J.sup id + 1), eventually_collision_bounds J L D]
    with r hinitr hupperr hr3 hrJ hcollision
  have hJinternal : ∀ d ∈ J, 0 < d ∧ d < r := by
    intro d hd
    have hlow := hJd₀ d hd
    have hsup : d ≤ J.sup id := Finset.le_sup (f := id) hd
    constructor <;> omega
  have hk := kappa_mem_unitInterval r J (fun d hd => (hJinternal d hd).2.le)
  have hprofile := separated_interval_of_bcClosure J hJne hr3 hJinternal hsep
    L D hcollision ha hclass
  have hstart : a * kappa r J ≤ δ :=
    (mul_le_of_le_one_right ha.le hk.2).trans haδ
  intro z hz
  by_cases hzδ : z ≤ δ
  · exact hinitr ⟨hz.1, hzδ⟩
  · exact hprofile ⟨hstart.trans (le_of_not_ge hzδ), hz.2.trans hupperr.le⟩

private theorem nonempty_of_kappa_pos {r : ℕ} {J : Finset ℕ} (hκ : 0 < kappa r J) :
    J.Nonempty := by
  by_contra h
  have hempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  obtain ⟨p, hp, hvalue⟩ := profileMaximum_attained r J (fun _ => 1)
  simp only [hempty, profilePolynomial, Finset.sum_empty] at hvalue
  have hzero : kappa r J = 0 := by simpa only [hempty, kappa] using hvalue.symm
  linarith

/-- Section 7, assuming the intervals below one third: a single fixed even
profile crosses `1/e` and reaches the rational endpoint `37/100`. -/
theorem eventually_interval_past_barrier_of_third {d₀ : ℕ}
    (hprop : ∀ d : ℕ, d₀ ≤ d → ∀ b : ℝ, b < 1 → HasBCInterval d (alpha d) b)
    (hthird : ∀ ρ : ℝ, ρ ∈ Ioo 0 ((1 : ℝ) / 3) → ∀ᶠ r : ℕ in atTop,
      Icc (alpha r) ρ ⊆ closedSingleTuranSpectrum r) :
    ∀ᶠ r : ℕ in atTop, Icc (alpha r) ((37 : ℝ) / 100) ⊆ closedSingleTuranSpectrum r := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_alpha_lt (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨lower, upper, hlower₀, hlower8, hlu, hprofile⟩ :=
    exists_fixed_residueProfile_binomial (σ := (83 : ℝ) / 250) (by norm_num) (max d₀ N)
  let J := residueProfile lower upper
  have hJne : J.Nonempty := by
    obtain ⟨r, hr⟩ := hprofile.exists
    apply nonempty_of_kappa_pos (r := r)
    have h := hr.2.2
    change (37 : ℝ) / 100 < (99 : ℝ) / 100 * kappa r J at h
    linarith
  have hJbounds : ∀ d ∈ J, lower ≤ d ∧ d ≤ upper := by
    intro d hd
    have h := mem_residueProfile.mp hd
    exact ⟨h.1, h.2.1⟩
  have hJd₀ : ∀ d ∈ J, d₀ ≤ d := by
    intro d hd
    exact (le_max_left _ _).trans (hlower₀.trans (hJbounds d hd).1)
  have hJa : ∀ d ∈ J, alpha d ≤ (1 / 4 : ℝ) := by
    intro d hd
    exact (hN d ((le_max_right _ _).trans (hlower₀.trans (hJbounds d hd).1))).le
  obtain ⟨L, D, hclass⟩ := choose_common_bc_classes hprop J
    (b := (99 : ℝ) / 100) (by norm_num) hJd₀ hJa
  have hthird' := hthird ((333 : ℝ) / 1000) (by norm_num)
  filter_upwards [hthird', hprofile, eventually_zeroTwoThreshold,
    eventually_ge_atTop (2 * upper ^ 2 + 2 * upper + 1),
    eventually_collision_bounds J L D]
    with r hthirdr hprofiler hthreshold hrlarge hcollision
  have hr : 2 * upper ^ 2 + 2 * upper < r := by omega
  have hJr : ∀ d ∈ J, d ≤ r := by
    intro d hd
    have h := (hJbounds d hd).2
    omega
  have hk := kappa_mem_unitInterval r J hJr
  intro z hz
  by_cases hzthird : z ≤ (333 : ℝ) / 1000
  · exact hthirdr ⟨hz.1, hzthird⟩
  · have hthirdz : (333 : ℝ) / 1000 < z := lt_of_not_ge hzthird
    have hstart : (1 / 4 : ℝ) * kappa r J ≤ z := by nlinarith [hk.2]
    have hstop : z ≤ (99 : ℝ) / 100 * kappa r J := hz.2.trans hprofiler.2.2.le
    apply even_profile_value_of_bcClosure_interval J hJne lower upper hlower8 hJbounds
      (fun _ hd => residueProfile_even hd) (fun _ => residueProfile_no_four)
      hr L D hcollision (by norm_num : (0 : ℝ) < 1 / 4) hclass
      (50000 / 150849) hthreshold z ⟨hstart, hstop⟩
    · linarith
    · have h := hprofiler.1
      change kappa r (erosionOne J) < (83 : ℝ) / 250 at h
      linarith
    · have h := hprofiler.2.1
      change kappa r (erosionTwo J) < (83 : ℝ) / 250 at h
      linarith

/-- The own-profile part of the proof, from a uniform bounded-collision
propagation theorem and one initial interval to the final fixed endpoint. -/
theorem eventually_interval_past_barrier_of_propagation {d₀ : ℕ} (hd₀ : 3 ≤ d₀)
    (hprop : ∀ d : ℕ, d₀ ≤ d → ∀ b : ℝ, b < 1 → HasBCInterval d (alpha d) b)
    (hinit : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop,
      Icc (alpha r) δ ⊆ closedSingleTuranSpectrum r) :
    ∀ᶠ r : ℕ in atTop, Icc (alpha r) ((37 : ℝ) / 100) ⊆ closedSingleTuranSpectrum r :=
  eventually_interval_past_barrier_of_third hprop
    (fun _ hρ => eventually_interval_below_third_of_propagation hd₀ hprop hinit hρ)

end SingleTuran
