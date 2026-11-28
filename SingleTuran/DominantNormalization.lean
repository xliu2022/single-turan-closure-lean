/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantEdgeAverage
public import SingleTuran.ProductBounds

/-! # Normalizing the signs of XOR coordinates

Positive products over every edge tuple force a consistent sign in each
factor. Complementing the negative factors preserves the XOR and makes all
factor edge counts sparse. The finite product bound then controls their sum.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

section Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, Nonempty (E i)]

/-- All positive products determine consistent coordinate signs, and the
sign flips have zero sum in `ZMod 2`. -/
theorem positive_products_normalize (b : ∀ i, E i → ℝ)
    (hprod : ∀ x : ∀ i, E i, 0 < ∏ i, b i (x i)) :
    ∃ flip : ι → ZMod 2, (∑ i, flip i) = 0 ∧
      ∀ i x, 0 < xorSign (flip i) * b i x := by
  classical
  let base : ∀ i, E i := fun i => Classical.choice inferInstance
  let flip : ι → ZMod 2 := fun i => if 0 < b i (base i) then 0 else 1
  have hnorm : ∀ i x, 0 < xorSign (flip i) * b i x := by
    intro i x
    let R := ∏ j ∈ Finset.univ.erase i, b j (base j)
    have hb : 0 < b i (base i) * R := by
      dsimp [R]
      rw [Finset.mul_prod_erase Finset.univ (fun j => b j (base j)) (Finset.mem_univ i)]
      exact hprod base
    have hx : 0 < b i x * R := by
      have hh := hprod (Function.update base i x)
      have heq := Finset.mul_prod_erase Finset.univ
        (fun j => b j (Function.update base i x j)) (Finset.mem_univ i)
      rw [Function.update_self] at heq
      have hrest : (∏ j ∈ Finset.univ.erase i, b j (Function.update base i x j)) = R := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hrest] at heq
      rw [← heq] at hh
      exact hh
    rcases mul_pos_iff.mp hb with ⟨hbpos, hRpos⟩ | ⟨hbneg, hRneg⟩
    · have hxpos : 0 < b i x := by
        rcases mul_pos_iff.mp hx with hgood | hbad
        · exact hgood.1
        · linarith [hbad.2]
      simpa [flip, hbpos] using hxpos
    · have hbnot : ¬ 0 < b i (base i) := by linarith
      have hxneg : b i x < 0 := by
        rcases mul_pos_iff.mp hx with hbad | hgood
        · linarith [hbad.2]
        · exact hgood.1
      simpa [flip, hbnot] using (neg_pos.mpr hxneg)
  refine ⟨flip, ?_, hnorm⟩
  have hp : 0 < ∏ i, xorSign (flip i) * b i (base i) :=
    Finset.prod_pos (fun i _ => hnorm i (base i))
  rw [Finset.prod_mul_distrib] at hp
  have hsignpos : 0 < ∏ i, xorSign (flip i) := by
    rcases mul_pos_iff.mp hp with hgood | hbad
    · exact hgood.1
    · linarith [hprod base, hbad.2]
  rw [← xorSign_sum Finset.univ flip] at hsignpos
  exact (xorSign_pos_iff _).mp hsignpos

end Signs

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

theorem zmod_two_complement_val (a : ZMod 2) :
    ((a + 1).val : ℝ) = 1 - (a.val : ℝ) := by
  have h : ∀ a : ZMod 2, (a + 1).val + a.val = 1 := by decide
  have hh : ((a + 1).val : ℝ) + (a.val : ℝ) = 1 := by exact_mod_cast h a
  linarith

section Hypergraph

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Sparse normalization and the total-token bound in Lemma 6.3, for actual
factor hypergraphs. The full lemma additionally needs the three-pair row
alignment argument and the lower bound on the allowed counts. -/
theorem sparse_xor_normalization
    (H : ∀ i, RGraph r (V i)) (hne : ∀ i, (H i).edges.Nonempty)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (M : ℕ) (hr : 2 * M ^ 2 + 2 * M < r)
    (hbound : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ≤ M) :
    ∃ g' : ∀ i, V i → ZMod 2,
      (∀ x, (f x : ZMod 2) = ∑ i, g' i (x i)) ∧
      (∀ i e, e ∈ (H i).edges → 2 * (∑ v ∈ e, (g' i v).val) < r) ∧
      (∀ e : ∀ i, Finset (V i), (∀ i, e i ∈ (H i).edges) →
        (∑ i, ∑ v ∈ e i, (g' i v).val) ≤ M) := by
  classical
  have hrpos : 0 < r := by omega
  have hrM : 2 * M < r := by omega
  letI : NeZero r := ⟨by omega⟩
  let E := fun i => {e : Finset (V i) // e ∈ (H i).edges}
  letI : ∀ i, Nonempty (E i) := fun i => ⟨⟨(hne i).choose, (hne i).choose_spec⟩⟩
  let b : ∀ i, E i → ℝ := fun i e =>
    1 - 2 * (∑ v ∈ e.val, ((g i v).val : ℝ)) / (r : ℝ)
  have hprod : ∀ x : ∀ i, E i, 0 < ∏ i, b i (x i) := by
    intro x
    have hlow : 0 < 1 - 2 * (M : ℝ) / (r : ℝ) := by
      apply sub_pos.mpr
      apply (div_lt_one (by exact_mod_cast hrpos : (0 : ℝ) < r)).mpr
      exact_mod_cast hrM
    exact hlow.trans_le (product_edge_bias_lower_bound H f hbinary g hxor M hbound
      (fun i => (x i).val) (fun i => (x i).property))
  obtain ⟨flip, hflip, hnorm⟩ := positive_products_normalize b hprod
  let g' : ∀ i, V i → ZMod 2 := fun i v => g i v + flip i
  have hxor' : ∀ x, (f x : ZMod 2) = ∑ i, g' i (x i) := by
    intro x
    simp only [g', Finset.sum_add_distrib, hflip, add_zero, hxor]
  have hhalf : ∀ i e, e ∈ (H i).edges → 2 * (∑ v ∈ e, (g' i v).val) < r := by
    intro i e he
    have hb := hnorm i (⟨e, he⟩ : E i)
    have heq : 1 - 2 * (∑ v ∈ e, ((g' i v).val : ℝ)) / (r : ℝ) =
        xorSign (flip i) * b i ⟨e, he⟩ := by
      rcases zmod_two_cases (flip i) with hzero | hone
      · simp [g', hzero, b]
      · simp only [g', hone, zmod_two_complement_val, xorSign_one]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          one_mul, mul_one, (H i).uniform e he]
        dsimp [b]
        field_simp
        ring
    rw [← heq] at hb
    have hdiv : 2 * (∑ v ∈ e, ((g' i v).val : ℝ)) / (r : ℝ) < 1 := by linarith
    have hh := (div_lt_one (by exact_mod_cast hrpos : (0 : ℝ) < r)).mp hdiv
    exact_mod_cast hh
  refine ⟨g', hxor', hhalf, ?_⟩
  intro e he
  let a := fun i => ∑ v ∈ e i, (g' i v).val
  apply sum_le_of_prod_one_sub_lower_bound a M r
    (fun i => hhalf i (e i) (he i)) hr
  simpa only [a, Nat.cast_sum] using
    product_edge_bias_lower_bound H f hbinary g' hxor' M hbound e he

end Hypergraph

end SingleTuran
