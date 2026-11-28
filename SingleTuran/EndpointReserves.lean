/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointRootColumn
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-! # Four isolated reserve indices

The auxiliary four-class construction adds four isolated indices to the
caterpillar. This file retains that extension as an actual graph and proves
that it does not change the root column on the original vertices.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Matrix Finset

abbrev ReserveVertex (m : ℕ) := CaterpillarVertex m ⊕ Fin 4

def reserveCaterpillar (ω : ℕ → Digit) (m : ℕ) : SimpleGraph (ReserveVertex m) :=
  (caterpillar ω m).sum (⊥ : SimpleGraph (Fin 4))

instance (ω : ℕ → Digit) (m : ℕ) : DecidableRel (reserveCaterpillar ω m).Adj := by
  intro i j
  cases i <;> cases j <;> simp only [reserveCaterpillar, SimpleGraph.sum_adj] <;>
    infer_instance

@[simp] theorem reserveCaterpillar_adj_inl_inl (ω : ℕ → Digit) (m : ℕ)
    (i j : CaterpillarVertex m) :
    (reserveCaterpillar ω m).Adj (Sum.inl i) (Sum.inl j) ↔ (caterpillar ω m).Adj i j := Iff.rfl

@[simp] theorem reserveCaterpillar_adj_inl_inr (ω : ℕ → Digit) (m : ℕ)
    (i : CaterpillarVertex m) (j : Fin 4) :
    ¬(reserveCaterpillar ω m).Adj (Sum.inl i) (Sum.inr j) := by
  simp [reserveCaterpillar]

@[simp] theorem reserveCaterpillar_adj_inr_inl (ω : ℕ → Digit) (m : ℕ)
    (i : Fin 4) (j : CaterpillarVertex m) :
    ¬(reserveCaterpillar ω m).Adj (Sum.inr i) (Sum.inl j) := by
  simp [reserveCaterpillar]

@[simp] theorem reserveCaterpillar_adj_inr_inr (ω : ℕ → Digit) (m : ℕ)
    (i j : Fin 4) : ¬(reserveCaterpillar ω m).Adj (Sum.inr i) (Sum.inr j) := not_false

@[simp] theorem card_reserve_vertices (m : ℕ) :
    Fintype.card (ReserveVertex m) = 15 * m + 4 := by
  simp [ReserveVertex]
  omega

theorem reserveCaterpillar_degree_inl (ω : ℕ → Digit) (m : ℕ)
    (v : CaterpillarVertex m) :
    (reserveCaterpillar ω m).degree (Sum.inl v) = (caterpillar ω m).degree v := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp [reserveCaterpillar]

theorem reserveCaterpillar_degree_inr (ω : ℕ → Digit) (m : ℕ) (v : Fin 4) :
    (reserveCaterpillar ω m).degree (Sum.inr v) = 0 := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp [reserveCaterpillar]

theorem reserveCaterpillar_degree_le_sixteen (ω : ℕ → Digit) (m : ℕ)
    (v : ReserveVertex m) : (reserveCaterpillar ω m).degree v ≤ 16 := by
  cases v with
  | inl v =>
    rw [reserveCaterpillar_degree_inl]
    exact caterpillar_degree_le_sixteen ω m v
  | inr v => rw [reserveCaterpillar_degree_inr]; omega

def reserveRoot (m : ℕ) (hm : 0 < m) : ReserveVertex m :=
  Sum.inl (Sum.inl ⟨0, hm⟩)

noncomputable def reserveMatrix (ω : ℕ → Digit) (s : ℝ) (m : ℕ) :
    Matrix (ReserveVertex m) (ReserveVertex m) ℝ :=
  s • (1 : Matrix (ReserveVertex m) (ReserveVertex m) ℝ) -
    (reserveCaterpillar ω m).adjMatrix ℝ

theorem reserveMatrix_blocks (ω : ℕ → Digit) (s : ℝ) (m : ℕ) :
    reserveMatrix ω s m = Matrix.fromBlocks (caterpillarMatrix ω s m) 0 0
      (Matrix.diagonal (fun _ : Fin 4 => s)) := by
  ext i j
  cases i <;> cases j <;>
    simp [reserveMatrix, caterpillarMatrix,
      SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem reserveMatrix_posDef (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) : (reserveMatrix ω s m).PosDef := by
  rw [reserveMatrix_blocks]
  have h := posDef_fromBlocks₂₂ (caterpillarMatrix ω s m)
    (0 : Matrix (CaterpillarVertex m) (Fin 4) ℝ)
    (Matrix.diagonal (fun _ : Fin 4 => s))
    (Matrix.PosDef.diagonal (fun _ => parameter_pos hs))
    (by simpa using caterpillarMatrix_posDef ω hs m)
  simpa using h

theorem reserveMatrix_inverse_original (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (i j : CaterpillarVertex m) :
    (reserveMatrix ω s m)⁻¹ (Sum.inl i) (Sum.inl j) =
      (caterpillarMatrix ω s m)⁻¹ i j := by
  rw [reserveMatrix_blocks]
  have h := inv_fromBlocks_inl_inl (caterpillarMatrix ω s m)
    (0 : Matrix (CaterpillarVertex m) (Fin 4) ℝ)
    (Matrix.diagonal (fun _ : Fin 4 => s))
    (Matrix.PosDef.diagonal (fun _ => parameter_pos hs))
    (by simpa using caterpillarMatrix_posDef ω hs m) i j
  simpa using h

theorem reserveMatrix_inverse_reserve (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (i : Fin 4) (j : CaterpillarVertex m) :
    (reserveMatrix ω s m)⁻¹ (Sum.inr i) (Sum.inl j) = 0 := by
  rw [reserveMatrix_blocks]
  have h := inv_fromBlocks_inr_inl (caterpillarMatrix ω s m)
    (0 : Matrix (CaterpillarVertex m) (Fin 4) ℝ)
    (Matrix.diagonal (fun _ : Fin 4 => s))
    (Matrix.PosDef.diagonal (fun _ => parameter_pos hs))
    (by simpa using caterpillarMatrix_posDef ω hs m) i j
  simpa using h

theorem reserve_root_inverse (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) :
    (reserveMatrix ω s m)⁻¹ (reserveRoot m hm) (reserveRoot m hm) =
      cfTruncation ω s m := by
  rw [reserveRoot, reserveMatrix_inverse_original ω hs, caterpillar_root_inverse ω hs m hm]

theorem reserve_rootColumn_nonneg (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) (v : ReserveVertex m) :
    0 ≤ (reserveMatrix ω s m)⁻¹ v (reserveRoot m hm) := by
  cases v with
  | inl v =>
    rw [reserveRoot, reserveMatrix_inverse_original ω hs]
    exact caterpillar_rootColumn_nonneg ω hs m hm v
  | inr v => rw [reserveRoot, reserveMatrix_inverse_reserve ω hs]

theorem reserve_rootColumn_spine_bound (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (reserveMatrix ω s m)⁻¹ (Sum.inl (Sum.inl i)) (reserveRoot m hm) ≤
      (3 / 4 : ℝ) ^ (i.val + 1) := by
  rw [reserveRoot, reserveMatrix_inverse_original ω hs]
  exact caterpillar_rootColumn_spine_bound ω hs m hm i

theorem reserve_rootColumn_extra (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) (i : Fin m × Fin 14) :
    (reserveMatrix ω s m)⁻¹ (Sum.inl (Sum.inr i)) (reserveRoot m hm) =
      if i.2.val < (ω i.1.val).val + 5 then
        (reserveMatrix ω s m)⁻¹ (Sum.inl (Sum.inl i.1)) (reserveRoot m hm) / s else 0 := by
  simp only [reserveRoot, reserveMatrix_inverse_original ω hs,
    caterpillar_inverse_extra ω hs, caterpillar_inverse_spine ω hs]

theorem reserve_rootColumn_reserve (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) (i : Fin 4) :
    (reserveMatrix ω s m)⁻¹ (Sum.inr i) (reserveRoot m hm) = 0 := by
  exact reserveMatrix_inverse_reserve ω hs m i _

end SingleTuran.Endpoint
