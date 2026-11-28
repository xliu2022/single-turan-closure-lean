/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointSpineMatrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! # The actual finite rooted caterpillar

There are `m` spine vertices and fourteen extra vertices at every spine
position. Exactly `digit + 5` of these are leaves; the others are isolated.
Thus the graph has exactly `15 * m` vertices, as in the supplied endpoint
manuscript, including the padding vertices.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Finset Matrix

abbrev CaterpillarVertex (m : ℕ) := Fin m ⊕ (Fin m × Fin 14)

def caterpillarAdj (ω : ℕ → Digit) {m : ℕ} :
    CaterpillarVertex m → CaterpillarVertex m → Prop
  | Sum.inl i, Sum.inl j => spineAdjacent i j
  | Sum.inl i, Sum.inr j => i = j.1 ∧ j.2.val < (ω i.val).val + 5
  | Sum.inr i, Sum.inl j => j = i.1 ∧ i.2.val < (ω j.val).val + 5
  | Sum.inr _, Sum.inr _ => False

instance (ω : ℕ → Digit) {m : ℕ} : DecidableRel (@caterpillarAdj ω m) := by
  intro i j
  cases i <;> cases j <;> simp only [caterpillarAdj] <;> infer_instance

def caterpillar (ω : ℕ → Digit) (m : ℕ) : SimpleGraph (CaterpillarVertex m) where
  Adj := caterpillarAdj ω
  symm.symm := by
    intro i j h
    cases i <;> cases j <;> simp only [caterpillarAdj] at h ⊢
    · exact spineAdjacent_symm.mp h
    · exact h
    · exact h
  loopless.irrefl := by
    intro i
    cases i <;> simp [caterpillarAdj]

instance (ω : ℕ → Digit) (m : ℕ) : DecidableRel (caterpillar ω m).Adj :=
  inferInstanceAs (DecidableRel (caterpillarAdj ω))

@[simp] theorem caterpillar_adj (ω : ℕ → Digit) (m : ℕ) (i j : CaterpillarVertex m) :
    (caterpillar ω m).Adj i j ↔ caterpillarAdj ω i j := Iff.rfl

@[simp] theorem card_caterpillar_vertices (m : ℕ) :
    Fintype.card (CaterpillarVertex m) = 15 * m := by
  simp [CaterpillarVertex, Nat.mul_comm]
  omega

def attachedSlots (d : Digit) : Finset (Fin 14) :=
  Finset.univ.filter (fun k => k.val < d.val + 5)

theorem card_attachedSlots (d : Digit) : (attachedSlots d).card = d.val + 5 := by
  fin_cases d <;> decide

theorem sum_attachedSlots (d : Digit) :
    (∑ k : Fin 14, if k.val < d.val + 5 then (1 : ℝ) else 0) = digitValue d := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show Finset.univ.filter (fun k : Fin 14 => k.val < d.val + 5) = attachedSlots d from rfl,
    card_attachedSlots]
  simp [digitValue]

theorem spineNeighborCount_le_two {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (spineAdjacent i)).card ≤ 2 := by
  have hleft : (Finset.univ.filter (fun j : Fin m => i.val + 1 = j.val)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    apply Fin.ext
    exact (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2
  have hright : (Finset.univ.filter (fun j : Fin m => j.val + 1 = i.val)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    apply Fin.ext
    have hj := (Finset.mem_filter.mp hj).2
    have hk := (Finset.mem_filter.mp hk).2
    omega
  have heq : Finset.univ.filter (spineAdjacent i) =
      (Finset.univ.filter (fun j : Fin m => i.val + 1 = j.val)) ∪
      (Finset.univ.filter (fun j : Fin m => j.val + 1 = i.val)) := by
    ext j
    simp [spineAdjacent]
  rw [heq]
  exact (Finset.card_union_le _ _).trans (by omega)

theorem caterpillar_degree_spine (ω : ℕ → Digit) (m : ℕ) (i : Fin m) :
    (caterpillar ω m).degree (Sum.inl i) =
      (Finset.univ.filter (spineAdjacent i)).card + (ω i.val).val + 5 := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [caterpillar_adj, caterpillarAdj, Fintype.sum_prod_type]
  have hinner : (∑ j : Fin m, ∑ k : Fin 14,
      if i = j ∧ k.val < (ω i.val).val + 5 then (1 : ℕ) else 0) =
      (ω i.val).val + 5 := by
    simp_rw [ite_and]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, ← Finset.sum_filter]
      simpa [attachedSlots] using card_attachedSlots (ω i.val)
    · intro j hj hji
      simp [Ne.symm hji]
    · simp
  rw [hinner]
  omega

theorem caterpillar_degree_extra (ω : ℕ → Digit) (m : ℕ) (i : Fin m × Fin 14) :
    (caterpillar ω m).degree (Sum.inr i) =
      if i.2.val < (ω i.1.val).val + 5 then 1 else 0 := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [caterpillar_adj, caterpillarAdj, if_false, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i.1]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem caterpillar_degree_le_sixteen (ω : ℕ → Digit) (m : ℕ)
    (v : CaterpillarVertex m) : (caterpillar ω m).degree v ≤ 16 := by
  cases v with
  | inl i =>
    rw [caterpillar_degree_spine]
    have hp := spineNeighborCount_le_two i
    have hd := (ω i.val).isLt
    omega
  | inr i =>
    rw [caterpillar_degree_extra]
    split_ifs <;> omega

noncomputable def caterpillarMatrix (ω : ℕ → Digit) (s : ℝ) (m : ℕ) :
    Matrix (CaterpillarVertex m) (CaterpillarVertex m) ℝ :=
  s • (1 : Matrix (CaterpillarVertex m) (CaterpillarVertex m) ℝ) -
    (caterpillar ω m).adjMatrix ℝ

noncomputable def leafCoupling (ω : ℕ → Digit) (m : ℕ) :
    Matrix (Fin m) (Fin m × Fin 14) ℝ :=
  fun i j => if i = j.1 ∧ j.2.val < (ω i.val).val + 5 then -1 else 0

noncomputable def rawSpineMatrix (s : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun _ => s) - spineAdjacency m

theorem caterpillarMatrix_blocks (ω : ℕ → Digit) (s : ℝ) (m : ℕ) :
    caterpillarMatrix ω s m =
      Matrix.fromBlocks (rawSpineMatrix s m) (leafCoupling ω m) (leafCoupling ω m)ᴴ
        (Matrix.diagonal (fun _ : Fin m × Fin 14 => s)) := by
  ext i j
  cases i <;> cases j <;>
    simp [caterpillarMatrix, caterpillarAdj, SimpleGraph.adjMatrix_apply,
      rawSpineMatrix, spineAdjacency, leafCoupling, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply] <;> split_ifs <;> simp_all

end SingleTuran.Endpoint
