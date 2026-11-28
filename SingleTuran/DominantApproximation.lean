/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantClosure

/-! # Approximating profile coefficients with fixed collision bounds -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph Filter Set
open scoped BigOperators Topology

variable {r : ℕ} (J : Finset ℕ) (W : ℕ → J → Type)
  [∀ n d, Fintype (W n d)] [∀ n d, DecidableEq (W n d)]
  (T : ∀ n (d : J), RGraph d.val (W n d))

theorem tendsto_approximating_template_profiles
    (hJ : ∀ d ∈ J, d ≤ r) (c : ℕ → ℝ)
    (hcoeff : ∀ (d : J), Tendsto (fun n => (T n d).lagrangian) atTop (𝓝 (c d.val))) :
    Tendsto (fun n => profileMaximum r J (templateCoefficient J (W n) (T n)))
      atTop (𝓝 (profileMaximum r J c)) := by
  apply tendsto_profileMaximum r J hJ
  intro d hd
  simpa only [templateCoefficient, dif_pos hd] using hcoeff ⟨d, hd⟩

theorem eventually_template_edges_of_positive_coefficients
    (c : ℕ → ℝ) (hc : ∀ d ∈ J, 0 < c d)
    (hcoeff : ∀ (d : J), Tendsto (fun n => (T n d).lagrangian) atTop (𝓝 (c d.val))) :
    ∀ᶠ n : ℕ in atTop, ∀ d : J, (T n d).edges.Nonempty := by
  apply Filter.eventually_all.mpr
  intro d
  exact ((hcoeff d).eventually (Ioi_mem_nhds (hc d.val d.property))).mono
    (fun n hn => edges_nonempty_of_lagrangian_pos (T n d) hn)

/-- Fixed collision bounds survive coefficient approximation in the
separated case. The templates and their vertex sets may vary with `n`. -/
theorem separated_profile_mem_of_template_approximation
    (hJne : J.Nonempty) (hne : ∀ᶠ n : ℕ in atTop, ∀ d : J, (T n d).edges.Nonempty)
    (hr : 3 ≤ r) (hJinternal : ∀ d ∈ J, 0 < d ∧ d < r)
    (hseparated : SeparatedCounts (↑J))
    (L D : J → ℕ) (hT : ∀ n d, HasBoundedCollision (T n d) (L d) (D d))
    (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (c : ℕ → ℝ)
    (hcoeff : ∀ (d : J), Tendsto (fun n => (T n d).lagrangian) atTop (𝓝 (c d.val))) :
    profileMaximum r J c ∈ closedSingleTuranSpectrum r := by
  apply (isClosed_closedSingleTuranSpectrum r).mem_of_tendsto
    (tendsto_approximating_template_profiles J W T
      (fun d hd => (hJinternal d hd).2.le) c hcoeff)
  filter_upwards [hne] with n hn
  exact separated_profile_mem_closedSpectrum J (W n) (T n) hJne hn hr hJinternal
    hseparated L D (hT n) hcollision

/-- Strict limiting margins ensure all sufficiently accurate template
approximations satisfy the finite exceptional-factor thresholds. -/
theorem short_even_profile_mem_of_template_approximation
    (hJne : J.Nonempty) (hne : ∀ᶠ n : ℕ in atTop, ∀ d : J, (T n d).edges.Nonempty)
    (lower M : ℕ) (hlower : 8 ≤ lower)
    (hJbounds : ∀ b ∈ J, lower ≤ b ∧ b ≤ M)
    (hJeven : ∀ b ∈ J, Even b)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (hr : 2 * M ^ 2 + 2 * M < r)
    (L D : J → ℕ) (hT : ∀ n d, HasBoundedCollision (T n d) (L d) (D d))
    (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (c : ℕ → ℝ)
    (hcoeff : ∀ (d : J), Tendsto (fun n => (T n d).lagrangian) atTop (𝓝 (c d.val)))
    (threshold : ℝ) (hthreshold : IsZeroTwoThreshold r threshold)
    (hthreshold_lt : threshold < profileMaximum r J c)
    (hκ₁ : kappa r (erosionOne J) < profileMaximum r J c)
    (hκ₂ : kappa r (erosionTwo J) < profileMaximum r J c) :
    profileMaximum r J c ∈ closedSingleTuranSpectrum r := by
  have hJ : ∀ d ∈ J, d ≤ r := by
    intro d hd
    have hh := (hJbounds d hd).2
    omega
  have hlim := tendsto_approximating_template_profiles J W T hJ c hcoeff
  apply (isClosed_closedSingleTuranSpectrum r).mem_of_tendsto hlim
  filter_upwards [hne, hlim.eventually (Ioi_mem_nhds hthreshold_lt),
    hlim.eventually (Ioi_mem_nhds hκ₁), hlim.eventually (Ioi_mem_nhds hκ₂)] with n hnEdge hn h₁ h₂
  exact short_even_profile_mem_closedSpectrum J (W n) (T n) hJne hnEdge
    lower M hlower hJbounds hJeven hshort hr L D (hT n) hcollision
    (hthreshold.mono hn.le) h₁.le h₂.le

end SingleTuran
