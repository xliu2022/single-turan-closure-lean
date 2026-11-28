/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointThreeGraphs
public import SingleTuran.CollisionRelabel

/-! # The two-matching collision witness on the cyclic auxiliary vertices -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph

variable {I : Type*} [Fintype I] [DecidableEq I]

def auxColor : AuxVertex I → Fin 4
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 1
  | Sum.inr false => 2
  | Sum.inr true => 3

def auxCollisionGraph (σ : I ≃ I) : SimpleGraph (AuxVertex I) where
  Adj u v := match u, v with
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => i = j ∨ i = σ j
    | Sum.inl (Sum.inr j), Sum.inl (Sum.inl i) => i = j ∨ i = σ j
    | _, _ => False
  symm := by
    constructor
    rintro ((i | i) | b) ((j | j) | c) h <;> exact h
  loopless := by
    constructor
    rintro ((i | i) | b) h <;> exact h

theorem auxCollisionGraph_degree_le (σ : I ≃ I) (u : AuxVertex I) :
    Nat.card {v : AuxVertex I // (auxCollisionGraph σ).Adj u v} ≤ 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases u with ((i | i) | b)
  · have hsub : univ.filter (fun v => (auxCollisionGraph σ).Adj (auxX i) v) ⊆
        {auxY i, auxY (σ.symm i)} := by
      intro v hv
      have hadj := (mem_filter.mp hv).2
      rcases v with ((j | j) | b)
      · exact False.elim hadj
      · rcases hadj with h | h
        · simpa [h, auxY]
        · have hj : j = σ.symm i := (σ.symm_apply_eq.mpr h).symm
          simp [hj, auxY]
      · exact False.elim hadj
    exact (card_le_card hsub).trans card_le_two
  · have hsub : univ.filter (fun v => (auxCollisionGraph σ).Adj (auxY i) v) ⊆
        {auxX i, auxX (σ i)} := by
      intro v hv
      have hadj := (mem_filter.mp hv).2
      rcases v with ((j | j) | b)
      · rcases hadj with h | h <;> simp [h, auxX]
      · exact False.elim hadj
      · exact False.elim hadj
    exact (card_le_card hsub).trans card_le_two
  · have hsub : univ.filter (fun v => (auxCollisionGraph σ).Adj (Sum.inr b) v) ⊆
        (∅ : Finset (AuxVertex I)) := by
      intro v hv
      exact False.elim (mem_filter.mp hv).2
    exact (card_le_card hsub).trans (by rw [card_empty]; exact Nat.zero_le 2)

def AuxCommonCollision {r : ℕ} (σ : I ≃ I) (H : RGraph r (AuxVertex I)) : Prop :=
  ∀ e ∈ H.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → auxColor u = auxColor v →
    ∃ t ∈ e, (auxCollisionGraph σ).Adj u t ∨ (auxCollisionGraph σ).Adj v t

def auxCollisionData {r : ℕ} (σ : I ≃ I) (H : RGraph r (AuxVertex I))
    (h : AuxCommonCollision σ H) : CollisionData H 4 2 where
  label := auxColor
  auxiliary := auxCollisionGraph σ
  degree_le := auxCollisionGraph_degree_le σ
  collision := h

theorem graphP1_commonCollision (σ : I ≃ I) : AuxCommonCollision σ (graphP1 (I := I)) := by
  intro e he u hu v hv huv hcol
  obtain ⟨i, hei⟩ := mem_indexedUnion _ e |>.mp he
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_p1Fiber.mp hei
  refine ⟨auxX i, by simp, ?_⟩
  rcases mem_insert.mp hs with rfl | hs
  · rcases mem_insert.mp ht with rfl | ht
    · simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp_all [auxColor, auxCollisionGraph, auxX, auxY, auxZ]
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp_all [auxColor, auxCollisionGraph, auxX, auxY]
  · have hs' := mem_singleton.mp hs
    subst s
    rcases mem_insert.mp ht with rfl | ht
    · simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp_all [auxColor, auxCollisionGraph, auxX, auxZ0, auxZ]
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp_all [auxColor, auxCollisionGraph, auxX, auxY, auxZ0]

def swapAuxColor (c : Fin 4) : Fin 4 := if c = 0 then 1 else if c = 1 then 0 else c

theorem auxColor_auxTurn (σ : I ≃ I) (v : AuxVertex I) :
    auxColor ((auxTurn σ).symm v) = swapAuxColor (auxColor v) := by
  rcases v with ((i | i) | b)
  · rfl
  · rfl
  · cases b <;> rfl

private theorem auxTurn_symm_apply' (σ : I ≃ I) (v : AuxVertex I) :
    (auxTurn σ).symm v = Sum.elim (Sum.elim auxY (fun i => auxX (σ i))) Sum.inr v := rfl

theorem auxCollisionGraph_auxTurn (σ : I ≃ I) (u v : AuxVertex I)
    (h : (auxCollisionGraph (Equiv.refl I)).Adj ((auxTurn σ).symm u) ((auxTurn σ).symm v)) :
    (auxCollisionGraph σ).Adj u v := by
  rcases u with ((i | i) | b) <;> rcases v with ((j | j) | c)
  all_goals
    simp only [auxTurn_symm_apply', Sum.elim_inl, Sum.elim_inr] at h
    dsimp [auxCollisionGraph, auxX, auxY] at h ⊢ <;> tauto

theorem graphP2_commonCollision (σ : I ≃ I) : AuxCommonCollision σ (graphP2 σ) := by
  let C := (auxCollisionData (Equiv.refl I) _ (graphP1_commonCollision (Equiv.refl I))).relabel
    (auxTurn σ)
  intro e he u hu v hv huv hcol
  have hcol' : C.label u = C.label v := by
    change auxColor ((auxTurn σ).symm u) = auxColor ((auxTurn σ).symm v)
    rw [auxColor_auxTurn, auxColor_auxTurn, hcol]
  obtain ⟨t, ht, hAdj⟩ := C.collision e he u hu v hv huv hcol'
  refine ⟨t, ht, ?_⟩
  exact hAdj.elim (fun h => Or.inl (auxCollisionGraph_auxTurn σ u t h))
    (fun h => Or.inr (auxCollisionGraph_auxTurn σ v t h))

end SingleTuran.Endpoint
