/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantEvenProfile
public import SingleTuran.ProfileBounds
public import SingleTuran.Separation

/-! # Passing actual two-part targets to the single-forbidden spectrum

We use the inverse-homomorphism closure of the literal targets as the
template class in the separation theorem. Homomorphism monotonicity makes
its Lagrangian supremum equal to the literal target supremum.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph Set Filter
open scoped BigOperators Topology

variable (J : Finset ℕ) (W : J → Type)
  [∀ d, Fintype (W d)] [∀ d, DecidableEq (W d)]
  (T : ∀ d : J, RGraph d.val (W d))

def twoPartHomClass (r : ℕ) : HypergraphClass r :=
  fun G => ∃ n : ℕ, Nonempty (Hom G (twoPartTarget J W r T n))

theorem twoPartTarget_lagrangian_mem_class (r n : ℕ) :
    (twoPartTarget J W r T n).lagrangian ∈
      ClassLagrangianValues (twoPartHomClass J W T r) := by
  classical
  let G := twoPartTarget J W r T n
  let e := Fintype.equivFin (TargetVertex J W n)
  let G' := G.map e.toEmbedding
  have hback : Hom G' G := (G.mapEquivInverse e).toHom
  have hfwd : Hom G G' := (G.mapEmbedding e.toEmbedding).toHom
  exact ⟨Fintype.card (TargetVertex J W n), G', ⟨n, ⟨hback⟩⟩,
    le_antisymm hback.lagrangian_le hfwd.lagrangian_le⟩

theorem twoPartHomClass_sup_eq_of_tendsto (r : ℕ)
    (default : ∀ d : J, W d) (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r)
    (hlimit : Tendsto (fun n : ℕ => (twoPartTarget J W r T (n + 1)).lagrangian)
      atTop (𝓝 (profileMaximum r J (templateCoefficient J W T)))) :
    sSup (ClassLagrangianValues (twoPartHomClass J W T r)) =
      profileMaximum r J (templateCoefficient J W T) := by
  have hne : (ClassLagrangianValues (twoPartHomClass J W T r)).Nonempty :=
    ⟨_, twoPartTarget_lagrangian_mem_class J W T r 0⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro x ⟨m, G, ⟨n, ⟨φ⟩⟩, rfl⟩
    exact φ.lagrangian_le.trans
      (twoPartTarget_lagrangian_le_profile J W r T default n hJ)
  · apply le_of_tendsto hlimit
    exact Filter.Eventually.of_forall (fun n => le_csSup
      (classLagrangianValues_bddAbove (twoPartHomClass J W T r))
      (twoPartTarget_lagrangian_mem_class J W T r (n + 1)))

theorem templateCoefficient_pos_of_edges
    (default : ∀ d : J, W d) (hne : ∀ d, (T d).edges.Nonempty) (d : J) :
    0 < templateCoefficient J W T d.val := by
  letI : Nonempty (W d) := ⟨default d⟩
  rw [templateCoefficient_of_mem]
  have hnum : 0 < (d.val.factorial : ℝ) * (T d).edges.card :=
    mul_pos (by exact_mod_cast Nat.factorial_pos d.val)
      (by exact_mod_cast Finset.card_pos.mpr (hne d))
  have hden : 0 < (Fintype.card (W d) : ℝ) ^ d.val :=
    pow_pos (by exact_mod_cast Fintype.card_pos) _
  exact (div_pos hnum hden).trans_le (T d).normalized_edge_count_le_lagrangian

theorem twoPartHomClass_short_even_exclusion
    {r : ℕ} (default : ∀ d : J, W d)
    (lower M : ℕ) (hlower : 8 ≤ lower)
    (hJbounds : ∀ b ∈ J, lower ≤ b ∧ b ≤ M)
    (hJeven : ∀ b ∈ J, Even b)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (hr : 2 * M ^ 2 + 2 * M < r)
    (L D : J → ℕ) (hT : ∀ d, HasBoundedCollision (T d) (L d) (D d))
    (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (z : ℝ) (hvalue : profileMaximum r J (templateCoefficient J W T) = z)
    (hthreshold : IsZeroTwoThreshold r z)
    (hκ₁ : kappa r (erosionOne J) ≤ z) (hκ₂ : kappa r (erosionTwo J) ≤ z) :
    TemplateProductExclusion (twoPartHomClass J W T r) z := by
  intro ι _ _ _ V _ _ H hhigh U _ _ G hG
  obtain ⟨n, ⟨ψ⟩⟩ := hG
  rintro ⟨φ⟩
  exact twoPartTarget_short_even_excludes_hom J W T default n lower M hlower
    hJbounds hJeven hshort hr L D hT hcollision z hvalue hthreshold hκ₁ hκ₂
    ι V H hhigh ⟨ψ.comp φ⟩

/-- The final separation step for even profiles, with the independent
literal-target limit made explicit. `TargetSupremum` supplies that limit. -/
theorem short_even_profile_mem_closedSpectrum_of_target_limit
    {r : ℕ} (default : ∀ d : J, W d)
    (hJne : J.Nonempty) (hne : ∀ d, (T d).edges.Nonempty)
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
    (hlimit : Tendsto (fun n : ℕ => (twoPartTarget J W r T (n + 1)).lagrangian)
      atTop (𝓝 (profileMaximum r J (templateCoefficient J W T)))) :
    z ∈ closedSingleTuranSpectrum r := by
  have hJinternal : ∀ d ∈ J, 0 < d ∧ d < r := by
    intro d hd
    have hh := hJbounds d hd
    constructor <;> omega
  have hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r :=
    fun d hd => ⟨(hJinternal d hd).1, (hJinternal d hd).2.le⟩
  have hz0 : 0 < z := by
    rw [← hvalue]
    apply profileMaximum_pos_of_coefficient (fun d _ => templateCoefficient_nonneg J W T d)
    obtain ⟨d, hd⟩ := hJne
    exact ⟨d, hd, (hJ d hd).2, templateCoefficient_pos_of_edges J W T default hne ⟨d, hd⟩⟩
  have hz1 : z < 1 := by
    rw [← hvalue]
    apply profileMaximum_lt_one_of_internal_counts hJinternal
    intro d hd
    simpa only [templateCoefficient, dif_pos hd] using (T ⟨d, hd⟩).lagrangian_le_one
  apply separation_mem_closedSpectrum (twoPartHomClass J W T r)
    (twoPartHomClass_short_even_exclusion J W T default lower M hlower hJbounds hJeven
      hshort hr L D hT hcollision z hvalue hthreshold hκ₁ hκ₂)
    (by rw [twoPartHomClass_sup_eq_of_tendsto J W T r default hJ hlimit, hvalue])
    (by omega) hz0 hz1

theorem twoPartHomClass_separated_exclusion
    {r : ℕ} (default : ∀ d : J, W d)
    (hr : 3 ≤ r) (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r)
    (hseparated : SeparatedCounts (↑J))
    (L D : J → ℕ) (hT : ∀ d, HasBoundedCollision (T d) (L d) (D d))
    (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (z : ℝ) (hvalue : profileMaximum r J (templateCoefficient J W T) = z) :
    TemplateProductExclusion (twoPartHomClass J W T r) z := by
  intro ι _ _ _ V _ _ H hhigh U _ _ G hG
  obtain ⟨n, ⟨ψ⟩⟩ := hG
  rintro ⟨φ⟩
  exact twoPartTarget_separated_excludes_hom J W T default n hr hJ hseparated
    L D hT hcollision z hvalue ι V H hhigh ⟨ψ.comp φ⟩

theorem separated_profile_mem_closedSpectrum_of_target_limit
    {r : ℕ} (default : ∀ d : J, W d)
    (hJne : J.Nonempty) (hne : ∀ d, (T d).edges.Nonempty)
    (hr : 3 ≤ r) (hJinternal : ∀ d ∈ J, 0 < d ∧ d < r)
    (hseparated : SeparatedCounts (↑J))
    (L D : J → ℕ) (hT : ∀ d, HasBoundedCollision (T d) (L d) (D d))
    (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (z : ℝ) (hvalue : profileMaximum r J (templateCoefficient J W T) = z)
    (hlimit : Tendsto (fun n : ℕ => (twoPartTarget J W r T (n + 1)).lagrangian)
      atTop (𝓝 (profileMaximum r J (templateCoefficient J W T)))) :
    z ∈ closedSingleTuranSpectrum r := by
  have hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r :=
    fun d hd => ⟨(hJinternal d hd).1, (hJinternal d hd).2.le⟩
  have hz0 : 0 < z := by
    rw [← hvalue]
    apply profileMaximum_pos_of_coefficient (fun d _ => templateCoefficient_nonneg J W T d)
    obtain ⟨d, hd⟩ := hJne
    exact ⟨d, hd, (hJ d hd).2, templateCoefficient_pos_of_edges J W T default hne ⟨d, hd⟩⟩
  have hz1 : z < 1 := by
    rw [← hvalue]
    apply profileMaximum_lt_one_of_internal_counts hJinternal
    intro d hd
    simpa only [templateCoefficient, dif_pos hd] using (T ⟨d, hd⟩).lagrangian_le_one
  exact separation_mem_closedSpectrum (twoPartHomClass J W T r)
    (twoPartHomClass_separated_exclusion J W T default hr hJ hseparated L D hT
      hcollision z hvalue)
    (by rw [twoPartHomClass_sup_eq_of_tendsto J W T r default hJ hlimit, hvalue])
    (by omega) hz0 hz1

end SingleTuran
