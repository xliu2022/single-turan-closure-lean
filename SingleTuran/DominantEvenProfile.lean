/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantExclusion
public import SingleTuran.TargetTrace

/-! # Short even profiles for the actual two-part targets

The product exclusion below instantiates the independent target trace
theorem with its proved bounded-collision cancellation bound.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} (J : Finset ℕ) (W : J → Type)
  [∀ d, Fintype (W d)] [∀ d, DecidableEq (W d)]
  (T : ∀ d : J, RGraph d.val (W d))

theorem twoPartTarget_partTraceBound
    (default : ∀ d : J, W d) (n : ℕ)
    (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r)
    (L D : J → ℕ) (hT : ∀ d, HasBoundedCollision (T d) (L d) (D d))
    (hr : ∀ d, collisionBound d.val (L d) (D d) ≤ r) :
    PartTraceBound (twoPartTarget J W r T n) (targetLeft J W n)
      (profileMaximum r J (templateCoefficient J W T)) := by
  intro ι _ _ _ V _ _ H hedge φ h U hpart
  exact target_trace_bound J W T default H hedge φ h U hpart hJ L D hT hr

/-- The substantive no-map assertion in Proposition 6.5, for the literal
two-part target. All trace and erosion bounds are now proved, rather than
assumed as a product exclusion hypothesis. -/
theorem twoPartTarget_short_even_excludes_hom
    (default : ∀ d : J, W d) (n : ℕ)
    (lower M : ℕ) (hlower : 8 ≤ lower)
    (hJbounds : ∀ b ∈ J, lower ≤ b ∧ b ≤ M)
    (hJeven : ∀ b ∈ J, Even b)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (hr : 2 * M ^ 2 + 2 * M < r)
    (L D : J → ℕ) (hT : ∀ d, HasBoundedCollision (T d) (L d) (D d))
    (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (z : ℝ) (hvalue : profileMaximum r J (templateCoefficient J W T) = z)
    (hthreshold : IsZeroTwoThreshold r z)
    (hκ₁ : kappa r (erosionOne J) ≤ z) (hκ₂ : kappa r (erosionTwo J) ≤ z)
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)) (hhigh : ∀ i, z < (H i).lagrangian) :
    ¬ Nonempty (Hom (pi H) (twoPartTarget J W r T n)) := by
  have hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r := by
    intro d hd
    have hh := hJbounds d hd
    constructor <;> omega
  have hz : 0 ≤ z := by
    rw [← hvalue]
    exact profileMaximum_nonneg (fun d _ => templateCoefficient_nonneg J W T d)
  have htrace : PartTraceBound (twoPartTarget J W r T n) (targetLeft J W n) z := by
    rw [← hvalue]
    exact twoPartTarget_partTraceBound J W T default n hJ L D hT hcollision
  exact short_even_profile_excludes_hom (twoPartTarget J W r T n) (targetLeft J W n)
    J (twoPartTarget_counts J W r T n) lower M hlower hJbounds hJeven hshort hr
    z hz hthreshold hκ₁ hκ₂ htrace ι V H hhigh

theorem twoPartTarget_separated_excludes_hom
    (default : ∀ d : J, W d) (n : ℕ)
    (hr : 3 ≤ r) (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r)
    (hseparated : SeparatedCounts (↑J))
    (L D : J → ℕ) (hT : ∀ d, HasBoundedCollision (T d) (L d) (D d))
    (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (z : ℝ) (hvalue : profileMaximum r J (templateCoefficient J W T) = z)
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)) (hhigh : ∀ i, z < (H i).lagrangian) :
    ¬ Nonempty (Hom (pi H) (twoPartTarget J W r T n)) := by
  have hz : 0 ≤ z := by
    rw [← hvalue]
    exact profileMaximum_nonneg (fun d _ => templateCoefficient_nonneg J W T d)
  have htrace : PartTraceBound (twoPartTarget J W r T n) (targetLeft J W n) z := by
    rw [← hvalue]
    exact twoPartTarget_partTraceBound J W T default n hJ L D hT hcollision
  exact separated_profile_excludes_hom (twoPartTarget J W r T n) (targetLeft J W n)
    J (twoPartTarget_counts J W r T n) hr hseparated z hz htrace ι V H hhigh

end SingleTuran
