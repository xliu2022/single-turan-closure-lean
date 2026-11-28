/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantTargetClass
public import SingleTuran.TargetSupremum

/-! # Separated and short even profile values lie in the closed spectrum

These are the actual closure conclusions of Propositions 5.3 and 6.5.
The product exclusion, target supremum, and separation hypotheses are all
discharged by previously proved theorems.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} (J : Finset ℕ) (W : J → Type)
  [∀ d, Fintype (W d)] [∀ d, DecidableEq (W d)]
  (T : ∀ d : J, RGraph d.val (W d))

theorem template_vertices_nonempty_of_edges
    (hJ : ∀ d ∈ J, 0 < d) (hne : ∀ d, (T d).edges.Nonempty) :
    ∀ d : J, Nonempty (W d) := by
  intro d
  obtain ⟨e, he⟩ := hne d
  have hc : 0 < e.card := by rw [(T d).uniform e he]; exact hJ d.val d.property
  obtain ⟨v, _⟩ := Finset.card_pos.mp hc
  exact ⟨v⟩

/-- Proposition 6.5, using the pointwise zero-or-two threshold API.
The finite threshold inequality `tau r ≤ z` implies this API. -/
theorem short_even_profile_mem_closedSpectrum
    (hJne : J.Nonempty) (hne : ∀ d, (T d).edges.Nonempty)
    (lower M : ℕ) (hlower : 8 ≤ lower)
    (hJbounds : ∀ b ∈ J, lower ≤ b ∧ b ≤ M)
    (hJeven : ∀ b ∈ J, Even b)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (hr : 2 * M ^ 2 + 2 * M < r)
    (L D : J → ℕ) (hT : ∀ d, HasBoundedCollision (T d) (L d) (D d))
    (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (hthreshold : IsZeroTwoThreshold r (profileMaximum r J (templateCoefficient J W T)))
    (hκ₁ : kappa r (erosionOne J) ≤ profileMaximum r J (templateCoefficient J W T))
    (hκ₂ : kappa r (erosionTwo J) ≤ profileMaximum r J (templateCoefficient J W T)) :
    profileMaximum r J (templateCoefficient J W T) ∈ closedSingleTuranSpectrum r := by
  classical
  have hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r := by
    intro d hd
    have hh := hJbounds d hd
    constructor <;> omega
  letI : ∀ d, Nonempty (W d) :=
    template_vertices_nonempty_of_edges J W T (fun d hd => (hJ d hd).1) hne
  let default : ∀ d : J, W d := fun d => Classical.choice (inferInstance : Nonempty (W d))
  exact short_even_profile_mem_closedSpectrum_of_target_limit J W T default hJne hne
    lower M hlower hJbounds hJeven hshort hr L D hT hcollision _ rfl hthreshold hκ₁ hκ₂
    (twoPartTarget_lagrangian_tendsto_profile J W T hJ)

/-- Proposition 5.3 for literal finite templates and separated counts. -/
theorem separated_profile_mem_closedSpectrum
    (hJne : J.Nonempty) (hne : ∀ d, (T d).edges.Nonempty)
    (hr : 3 ≤ r) (hJinternal : ∀ d ∈ J, 0 < d ∧ d < r)
    (hseparated : SeparatedCounts (↑J))
    (L D : J → ℕ) (hT : ∀ d, HasBoundedCollision (T d) (L d) (D d))
    (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r) :
    profileMaximum r J (templateCoefficient J W T) ∈ closedSingleTuranSpectrum r := by
  classical
  have hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r :=
    fun d hd => ⟨(hJinternal d hd).1, (hJinternal d hd).2.le⟩
  letI : ∀ d, Nonempty (W d) :=
    template_vertices_nonempty_of_edges J W T (fun d hd => (hJ d hd).1) hne
  let default : ∀ d : J, W d := fun d => Classical.choice (inferInstance : Nonempty (W d))
  exact separated_profile_mem_closedSpectrum_of_target_limit J W T default hJne hne
    hr hJinternal hseparated L D hT hcollision _ rfl
    (twoPartTarget_lagrangian_tendsto_profile J W T hJ)

end SingleTuran
