/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Product
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Enumerated edges and coordinate switches -/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

section Enumeration

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- Two distinct prescribed vertices can occupy the first two positions of
an enumerated edge of a pair-covered hypergraph. -/
theorem exists_enumeration_pair (hr : 2 ≤ r) {H : RGraph r V}
    (hH : H.TwoCovered) {x y : V} (hxy : x ≠ y) :
    ∃ a : Fin r → V, Function.Injective a ∧
      Finset.univ.image a ∈ H.edges ∧
      a ⟨0, by omega⟩ = x ∧ a ⟨1, by omega⟩ = y := by
  classical
  obtain ⟨e, he, hx, hy⟩ := hH hxy
  let t := edgeEnumeration he
  let p : Bool → Fin r := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let q : Bool → e := fun b => if b then ⟨y, hy⟩ else ⟨x, hx⟩
  have hp : Function.Injective p := by
    intro b c h
    cases b <;> cases c <;> simp_all [p, Fin.ext_iff]
  have hq : Function.Injective q := by
    intro b c h
    cases b <;> cases c <;> simp_all [q, Subtype.ext_iff, Ne.symm hxy]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun b => t (p b)) q
    (t.injective.comp hp) hq
  let a : Fin r → V := fun k => (σ (t k)).val
  have ha : Function.Injective a := Subtype.val_injective.comp (σ.injective.comp t.injective)
  have himg : Finset.univ.image a = e := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact (σ (t k)).property
    · intro hv
      obtain ⟨k, hk⟩ := (t.trans σ).surjective ⟨v, hv⟩
      exact ⟨k, congrArg Subtype.val hk⟩
  refine ⟨a, ha, himg ▸ he, ?_, ?_⟩
  · exact congrArg Subtype.val (hσ false)
  · exact congrArg Subtype.val (hσ true)

end Enumeration

section Product

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Aligning enumerated factor edges gives an actual edge of the categorical
product. -/
theorem pi_edge_of_enumerations (H : ∀ i, RGraph r (V i))
    (a : ∀ i, Fin r → V i) (hinj : ∀ i, Function.Injective (a i))
    (hedge : ∀ i, Finset.univ.image (a i) ∈ (H i).edges) :
    Finset.univ.image (fun k i => a i k) ∈ (pi H).edges := by
  classical
  apply mem_pi.mpr
  constructor
  · have hi : Function.Injective (fun k i => a i k) := by
      intro k l h
      exact hinj (Classical.choice ‹Nonempty ι›) (congrFun h _)
    rw [Finset.card_image_of_injective _ hi]
    simp
  · intro i
    simpa only [Finset.image_image, Function.comp_def] using hedge i

/-- The edge sum can be computed from its enumeration. -/
theorem sum_pi_enumeration {G : Type*} [AddCommMonoid G]
    (f : (∀ i, V i) → G) (a : ∀ i, Fin r → V i)
    (hinj : ∀ i, Function.Injective (a i)) :
    (∑ x ∈ Finset.univ.image (fun k i => a i k), f x) =
      ∑ k, f (fun i => a i k) := by
  classical
  apply Finset.sum_image
  intro k _ l _ h
  exact hinj (Classical.choice ‹Nonempty ι›) (congrFun h _)

end Product

/-- If a finite type has at least three elements, a third point avoids any
two prescribed points. -/
theorem exists_ne_two {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) (x y : V) : ∃ z : V, z ≠ x ∧ z ≠ y := by
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x, y} : Finset V).card < (Finset.univ : Finset V).card from
      lt_of_le_of_lt Finset.card_le_two (by simpa only [Finset.card_univ] using (show 2 < Fintype.card V by omega)))
  refine ⟨z, ?_⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hz

end SingleTuran
