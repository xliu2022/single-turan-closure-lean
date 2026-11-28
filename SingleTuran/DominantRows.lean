/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.OrderedEdges
public import Mathlib.Data.Fintype.EquivFin

/-! # Prescribing the positions of the ones in an edge -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- Any set of positions of the correct cardinality can be the one-labelled
positions of an enumeration of an edge. This justifies the re-matching of
factor edges in the dominant-coordinate proof. -/
theorem edge_enumeration_with_prescribed_ones {H : RGraph r V}
    {e : Finset V} (he : e ∈ H.edges)
    (g : V → ℕ) (hbinary : ∀ v, g v ≤ 1)
    (S : Finset (Fin r)) (hcard : S.card = ∑ v ∈ e, g v) :
    ∃ a : Fin r → V, Function.Injective a ∧
      Finset.univ.image a = e ∧
      (∀ k, g (a k) = 1 ↔ k ∈ S) := by
  classical
  let t := edgeEnumeration he
  let a₀ : Fin r → V := fun k => (t k).val
  have ha₀ : Function.Injective a₀ := Subtype.val_injective.comp t.injective
  have he₀ : Finset.univ.image a₀ = e := by
    ext v
    constructor
    · intro hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact (t k).property
    · intro hv
      obtain ⟨k, hk⟩ := t.surjective ⟨v, hv⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩
  let A := Finset.univ.filter (fun k => g (a₀ k) = 1)
  have hbit (k : Fin r) : g (a₀ k) = if k ∈ A then 1 else 0 := by
    by_cases hk : k ∈ A
    · rw [ite_eq_left hk]
      exact (Finset.mem_filter.mp hk).2
    · rw [ite_eq_right hk]
      have hn : g (a₀ k) ≠ 1 := by
        intro h
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hb := hbinary (a₀ k)
      omega
  have hAcard : A.card = ∑ v ∈ e, g v := by
    calc
      A.card = ∑ k : Fin r, g (a₀ k) := by simp_rw [hbit]; simp
      _ = ∑ v ∈ e, g v := by
        rw [← he₀]
        symm
        apply Finset.sum_image
        intro k _ l _ hkl
        exact ha₀ hkl
  let eqv : A ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hAcard, hcard])
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun a : A => a.val) (fun a : A => (eqv a).val)
    Subtype.val_injective (Subtype.val_injective.comp eqv.injective)
  have hσ_mem (k : Fin r) : σ k ∈ S ↔ k ∈ A := by
    constructor
    · intro hk
      obtain ⟨a, ha⟩ := eqv.surjective ⟨σ k, hk⟩
      have hsame : σ a.val = σ k := (hσ a).trans (congrArg Subtype.val ha)
      exact σ.injective hsame ▸ a.property
    · intro hk
      rw [hσ ⟨k, hk⟩]
      exact (eqv ⟨k, hk⟩).property
  let a : Fin r → V := a₀ ∘ σ.symm
  refine ⟨a, ha₀.comp σ.symm.injective, ?_, ?_⟩
  · rw [← he₀]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨σ.symm k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨σ k, by simp [a]⟩
  · intro k
    have hh := hσ_mem (σ.symm k)
    simp only [Equiv.apply_symm_apply] at hh
    change g (a₀ (σ.symm k)) = 1 ↔ k ∈ S
    rw [hh]
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]

end SingleTuran
