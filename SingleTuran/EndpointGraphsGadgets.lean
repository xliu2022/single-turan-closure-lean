/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointGraphsBasic

/-! # The two nonpartite auxiliary four-graphs

For each fixed `a_i`, a permutation of the two middle vertex classes
turns a complete four-partite fiber into the displayed `G1` fiber. The
permutation keeps `b_i,c_i` fixed and swaps `b_j,c_j` for `j ≠ i`.
The `a`-vertex recovers the fiber index, so different index tuples never
produce repeated edges. `G2` is obtained by swapping the two halves.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def middleSwapFun (i : I) : Vertex I → Vertex I
  | Sum.inl (Sum.inl j) => aVertex j
  | Sum.inl (Sum.inr j) => if j = i then bVertex j else cVertex j
  | Sum.inr (Sum.inl j) => if j = i then cVertex j else bVertex j
  | Sum.inr (Sum.inr j) => dVertex j

theorem middleSwapFun_involutive (i : I) : Function.Involutive (middleSwapFun i) := by
  rintro ((j | j) | (j | j))
  · rfl
  · by_cases h : j = i <;> simp [middleSwapFun, aVertex, bVertex, cVertex, dVertex, h]
  · by_cases h : j = i <;> simp [middleSwapFun, aVertex, bVertex, cVertex, dVertex, h]
  · rfl

def middleSwap (i : I) : Vertex I ≃ Vertex I where
  toFun := middleSwapFun i
  invFun := middleSwapFun i
  left_inv := middleSwapFun_involutive i
  right_inv := middleSwapFun_involutive i

@[simp] theorem middleSwap_symm (i : I) : (middleSwap i).symm = middleSwap i := rfl
@[simp] theorem middleSwap_a (i j : I) : middleSwap i (aVertex j) = aVertex j := rfl
@[simp] theorem middleSwap_b (i j : I) :
    middleSwap i (bVertex j) = if j = i then bVertex j else cVertex j := rfl
@[simp] theorem middleSwap_c (i j : I) :
    middleSwap i (cVertex j) = if j = i then cVertex j else bVertex j := rfl
@[simp] theorem middleSwap_d (i j : I) : middleSwap i (dVertex j) = dVertex j := rfl

def g1Edge (q : Quad I) : Finset (Vertex I) :=
  (quartet q).map (middleSwap q.1).toEmbedding

@[simp] theorem g1Edge_card (q : Quad I) : (g1Edge q).card = 4 := by
  simp [g1Edge]

@[simp] theorem mem_g1Edge_a (i : I) (q : Quad I) :
    aVertex i ∈ g1Edge q ↔ i = q.1 := by
  simp [g1Edge]

theorem g1Edge_injective : Function.Injective (g1Edge (I := I)) := by
  intro p q hpq
  have hi : p.1 = q.1 := (mem_g1Edge_a p.1 q).mp (hpq ▸ (mem_g1Edge_a p.1 p).mpr rfl)
  have hmap : (quartet p).map (middleSwap p.1).toEmbedding =
      (quartet q).map (middleSwap p.1).toEmbedding := by
    simpa only [g1Edge, ← hi] using hpq
  exact quartet_injective (map_injective _ hmap)

def graphG1 : RGraph 4 (Vertex I) where
  edges := univ.image g1Edge
  uniform := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    exact g1Edge_card q

theorem weight_middleSwap (a b c d : I → ℝ) (i : I) :
    (fun v => weight a b c d (middleSwap i v)) =
      weight a (fun j => if j = i then b j else c j)
        (fun j => if j = i then c j else b j) d := by
  funext v
  rcases v with ((j | j) | (j | j))
  · rfl
  · change weight a b c d (middleSwap i (bVertex j)) = if j = i then b j else c j
    rw [middleSwap_b]
    split_ifs <;> rfl
  · change weight a b c d (middleSwap i (cVertex j)) = if j = i then c j else b j
    rw [middleSwap_c]
    split_ifs <;> rfl
  · rfl

theorem prod_g1Edge (a b c d : I → ℝ) (q : Quad I) :
    (∏ v ∈ g1Edge q, weight a b c d v) =
      a q.1 * (if q.2.1 = q.1 then b q.2.1 else c q.2.1) *
        (if q.2.2.1 = q.1 then c q.2.2.1 else b q.2.2.1) * d q.2.2.2 := by
  unfold g1Edge
  rw [prod_map]
  change (∏ v ∈ quartet q, (fun v => weight a b c d (middleSwap q.1 v)) v) = _
  rw [weight_middleSwap, prod_quartet]

private theorem sum_replace (b c : I → ℝ) (i : I) :
    (∑ j, if j = i then b j else c j) = b i + (∑ j, c j) - c i := by
  have heq : (∑ j, if j = i then b j else c j) =
      b i + ∑ j ∈ univ.erase i, c j := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [ite_true]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp only [(mem_erase.mp hj).1, ite_false]
  rw [heq]
  have hsum := sum_erase_add (univ (α := I)) c (mem_univ i)
  linarith

theorem polynomial_graphG1 (a b c d : I → ℝ) :
    (graphG1 (I := I)).polynomial (weight a b c d) =
      24 * ((∑ i, d i) * ∑ i, a i * (b i + (∑ j, c j) - c i) *
        ((∑ j, b j) - b i + c i)) := by
  unfold RGraph.polynomial graphG1
  rw [sum_image g1Edge_injective.injOn]
  simp only [prod_g1Edge, Fintype.sum_prod_type]
  norm_num only [Nat.factorial]
  have hfactor : (∑ i, ∑ j, ∑ k, ∑ l,
      a i * (if j = i then b j else c j) *
        (if k = i then c k else b k) * d l) =
      (∑ l, d l) * ∑ i, a i * (∑ j, if j = i then b j else c j) *
        (∑ k, if k = i then c k else b k) := by
    simp only [mul_assoc, ← mul_sum, ← sum_mul]
    conv_rhs => rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hfactor]
  simp_rw [sum_replace]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

def halfSwap : Vertex I ≃ Vertex I := Equiv.sumComm (I ⊕ I) (I ⊕ I)

def graphG2 : RGraph 4 (Vertex I) :=
  (graphG1 (I := I)).map halfSwap.toEmbedding

theorem weight_halfSwap (a b c d : I → ℝ) :
    (fun v => weight a b c d (halfSwap v)) = weight c d a b := by
  funext v
  rcases v with ((j | j) | (j | j)) <;> rfl

theorem polynomial_graphG2 (a b c d : I → ℝ) :
    (graphG2 (I := I)).polynomial (weight a b c d) =
      24 * ((∑ i, b i) * ∑ i, c i * (a i + (∑ j, d j) - d i) *
        ((∑ j, a j) - a i + d i)) := by
  rw [graphG2, RGraph.polynomial_map]
  change (graphG1 (I := I)).polynomial (fun v => weight a b c d (halfSwap v)) = _
  rw [weight_halfSwap, polynomial_graphG1]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

end SingleTuran.Endpoint
