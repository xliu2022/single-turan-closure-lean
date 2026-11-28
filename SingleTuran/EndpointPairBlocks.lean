/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointThreeCollision
public import SingleTuran.InitialJoinBound
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Disjoint paired four-sets for the added ten-edges -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def pairBlock (q : J × Bool ↪ X) (j : J) : Finset (AuxVertex X) :=
  {auxX (q (j, false)), auxY (q (j, false)), auxX (q (j, true)), auxY (q (j, true))}

theorem pairBlock_card (q : J × Bool ↪ X) (j : J) : (pairBlock q j).card = 4 := by
  have hne : q (j, false) ≠ q (j, true) := by
    intro h
    have hf := congrArg Prod.snd (q.injective h)
    cases hf
  simp [pairBlock, auxX, auxY, hne, Ne.symm hne]

theorem mem_pairBlock (q : J × Bool ↪ X) (j : J) (v : AuxVertex X) :
    v ∈ pairBlock q j ↔ ∃ b : Bool, v = auxX (q (j, b)) ∨ v = auxY (q (j, b)) := by
  simp only [pairBlock, mem_insert, mem_singleton, Bool.exists_bool]
  tauto

theorem pairBlock_nonempty (q : J × Bool ↪ X) (j : J) : (pairBlock q j).Nonempty :=
  ⟨auxX (q (j, false)), (mem_pairBlock q j _).mpr ⟨false, Or.inl rfl⟩⟩

theorem pairBlock_disjoint (q : J × Bool ↪ X) {j k : J} (hjk : j ≠ k) :
    Disjoint (pairBlock q j) (pairBlock q k) := by
  apply disjoint_left.mpr
  intro v hvj hvk
  obtain ⟨b, hb⟩ := (mem_pairBlock q j v).mp hvj
  obtain ⟨c, hc⟩ := (mem_pairBlock q k v).mp hvk
  rcases hb with rfl | rfl
  · rcases hc with h | h
    · exact hjk (congrArg Prod.fst (q.injective (Sum.inl.inj (Sum.inl.inj h))))
    · simp [auxX, auxY] at h
  · rcases hc with h | h
    · simp [auxX, auxY] at h
    · exact hjk (congrArg Prod.fst (q.injective (auxY_injective h)))

theorem pairBlock_injective (q : J × Bool ↪ X) : Function.Injective (pairBlock q) := by
  intro j k hjk
  by_contra hne
  obtain ⟨v, hv⟩ := pairBlock_nonempty q j
  exact disjoint_left.mp (pairBlock_disjoint q hne) hv (hjk ▸ hv)

theorem prod_pairBlock (q : J × Bool ↪ X) (j : J) (a b : X → ℝ) (d0 d : ℝ) :
    (∏ v ∈ pairBlock q j, auxWeight a b d0 d v) =
      a (q (j, false))*b (q (j, false))*a (q (j, true))*b (q (j, true)) := by
  have hne : q (j, false) ≠ q (j, true) := by
    intro h
    have hf := congrArg Prod.snd (q.injective h)
    cases hf
  simp [pairBlock, auxX, auxY, hne, Ne.symm hne, auxWeight, mul_assoc]

def pairBlockGraph (q : J × Bool ↪ X) (j : J) : RGraph 4 (AuxVertex X) :=
  oneEdgeOn 4 (pairBlock q j) (pairBlock_card q j)

@[simp] theorem mem_pairBlockGraph (q : J × Bool ↪ X) (j : J) (e : Finset (AuxVertex X)) :
    e ∈ (pairBlockGraph q j).edges ↔ e = pairBlock q j := mem_oneEdgeOn

theorem polynomial_pairBlockGraph (q : J × Bool ↪ X) (j : J) (x : AuxVertex X → ℝ) :
    (pairBlockGraph q j).polynomial x = 24 * ∏ v ∈ pairBlock q j, x v := by
  norm_num [pairBlockGraph, oneEdgeOn, RGraph.polynomial]

theorem pairBlock_commonCollision (σ : X ≃ X) (q : J × Bool ↪ X) (j : J) :
    AuxCommonCollision σ (pairBlockGraph q j) := by
  intro e he u hu v hv huv hcol
  have heq := (mem_pairBlockGraph q j e).mp he
  subst e
  obtain ⟨b, hb⟩ := (mem_pairBlock q j u).mp hu
  rcases hb with rfl | rfl
  · refine ⟨auxY (q (j, b)), (mem_pairBlock q j _).mpr ⟨b, Or.inr rfl⟩, Or.inl ?_⟩
    exact Or.inl rfl
  · refine ⟨auxX (q (j, b)), (mem_pairBlock q j _).mpr ⟨b, Or.inl rfl⟩, Or.inl ?_⟩
    exact Or.inl rfl

private theorem pairCode_injective (a b : ℕ) (s t : Bool)
    (h : 2*a + (if s then 1 else 0) = 2*b + (if t then 1 else 0)) :
    a = b ∧ s = t := by
  cases s <;> cases t <;> norm_num at h ⊢ <;> omega

/-- Consecutive index pairs, with the second member strictly before the wrap. -/
def pairIndexEmbedding (n : ℕ) (hn : 2 * Fintype.card J ≤ n) : J × Bool ↪ Fin n where
  toFun p := ⟨2*(Fintype.equivFin J p.1).val + (if p.2 then 1 else 0), by
    have hi := (Fintype.equivFin J p.1).isLt
    cases p.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
  inj' := by
    rintro ⟨j, b⟩ ⟨k, c⟩ h
    have hv : 2*(Fintype.equivFin J j).val + (if b then 1 else 0) =
        2*(Fintype.equivFin J k).val + (if c then 1 else 0) := congrArg Fin.val h
    have hi := pairCode_injective _ _ _ _ hv
    exact Prod.ext ((Fintype.equivFin J).injective (Fin.ext hi.1)) hi.2

theorem pairIndexEmbedding_successor (n : ℕ) (hn : 2 * Fintype.card J ≤ n) (j : J) :
    pairIndexEmbedding n hn (j, true) = finRotate n (pairIndexEmbedding n hn (j, false)) := by
  cases n with
  | zero => exact Fin.elim0 (pairIndexEmbedding 0 hn (j, false))
  | succ n =>
    have hi := (Fintype.equivFin J j).isLt
    have hlt : 2*(Fintype.equivFin J j).val < n := by omega
    change (⟨2*(Fintype.equivFin J j).val+1, by omega⟩ : Fin (n+1)) =
      finRotate (n+1) ⟨2*(Fintype.equivFin J j).val, by omega⟩
    exact (finRotate_of_lt hlt).symm

end SingleTuran.Endpoint
