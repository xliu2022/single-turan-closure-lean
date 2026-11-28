/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenTemplates
public import SingleTuran.EndpointThreeMinimum
public import SingleTuran.EndpointAuxUniform
public import SingleTuran.EndpointAuxiliaryMaximum
public import SingleTuran.EndpointTenWeights

/-! # The explicit test weighting and the exact endpoint lower bound

This constructs a nonnegative mass-ten weighting of the literal ten-graph.
The base edge sum is one and the added edge sum is the displayed
`Psi/(4^5 n^4)`. Homogeneity then supplies the normalized Lagrangian bound.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

local instance tenTestDecidableEqReserveVertex (m : ℕ) : DecidableEq (ReserveVertex m) := inferInstance

local instance tenTestDecidableEqFourVertex (m : ℕ) : DecidableEq (Vertex (ReserveVertex m)) :=
  inferInstanceAs (DecidableEq ((ReserveVertex m ⊕ ReserveVertex m) ⊕
    (ReserveVertex m ⊕ ReserveVertex m)))

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Nonempty X]

def tenUniformTest (y : Vertex I → ℝ) : TenVertex X I → ℝ :=
  tenWeight (fun _ => 1) (fun _ => 1/2)
    (uniformAuxWeights X 3 (by norm_num)).vertexWeight y

theorem tenUniformTest_nonneg (y : Vertex I → ℝ) (hy : ∀ v, 0 ≤ y v) :
    ∀ v, 0 ≤ tenUniformTest (X := X) y v := by
  rintro (i | b | x | v)
  · norm_num [tenUniformTest, tenWeight]
  · norm_num [tenUniformTest, tenWeight]
  · exact (uniformAuxWeights X 3 (by norm_num)).vertexWeight_nonneg x
  · exact hy v

theorem sum_tenUniformTest (y : Vertex I → ℝ) (hy : (∑ v, y v) = 1) :
    (∑ v, tenUniformTest (X := X) y v) = 10 := by
  rw [tenUniformTest, sum_tenWeight, AuxWeights.sum_vertexWeight, uniformAuxWeights_S, hy]
  norm_num

theorem prod_pairBlock_uniform (q : J × Bool ↪ X) (j : J) :
    (∏ v ∈ pairBlock q j, (uniformAuxWeights X 3 (by norm_num)).vertexWeight v) =
      (1 / (Fintype.card X : ℝ))^4 := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
  rw [AuxWeights.vertexWeight, prod_pairBlock]
  dsimp [uniformAuxWeights]
  field_simp [hn]
  <;> ring

theorem polynomial_tenUniformTest (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (y : Vertex I → ℝ) (hy : (∑ v, y v) = 1) :
    (tenGraph σ q D).polynomial (tenUniformTest y) =
      ((10).factorial : ℝ) *
        (1 + (∑ j, (D j).polynomial y) / (96*(Fintype.card X : ℝ)^4)) := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
  have h₁ : (graphP1 (I := X)).polynomial
      (uniformAuxWeights X 3 (by norm_num)).vertexWeight = 6 := by
    rw [AuxWeights.polynomial_graphP1, uniformAuxWeights_P1]
    norm_num
  have h₂ : (graphP2 σ).polynomial
      (uniformAuxWeights X 3 (by norm_num)).vertexWeight = 6 := by
    rw [AuxWeights.polynomial_graphP2, uniformAuxWeights_P2]
    norm_num
  rw [tenUniformTest, polynomial_tenGraph_eq_add, polynomial_tenBaseGraph, polynomial_tenAddedGraph]
  simp only [prod_pairBlock_uniform, hy, h₁, h₂, prod_const_one, ← mul_sum]
  field_simp [hn]
  <;> ring

theorem seed_n_pos {n : ℕ} (hn : 2*seedQ ≤ n) : 0 < n := by
  have hq := seedQ_value
  omega

/-- The exact test point for every finite caterpillar prefix. -/
theorem seedTenGraph_test_weight (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : 2*seedQ ≤ n) :
    ∃ w : TenVertex (Fin n) (ReserveVertex m) → ℝ,
      (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 10 ∧
      (seedTenGraph ω m hm n hn).polynomial w =
        ((10).factorial : ℝ) *
          (1 + (CoefficientData.one seedL seedM).finitePsi ω m / (4^5*(n:ℝ)^4)) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (seed_n_pos hn)
  let c := CoefficientData.one seedL seedM
  obtain ⟨y, hy, hsum, hval⟩ :=
    (auxiliaryValue_mass_maximum c ω m hm (Y := 1) (by norm_num)).2
  refine ⟨tenUniformTest (X := Fin n) y, tenUniformTest_nonneg y hy,
    sum_tenUniformTest y hsum, ?_⟩
  have hpoly := polynomial_tenUniformTest (finRotate n) (seedPairEmbedding n hn)
    (listedGraph (reserveCaterpillar ω m) (reserveRoot m hm)) y hsum
  have hsumPoly : (∑ j : SeedIndex,
      (listedGraph (reserveCaterpillar ω m) (reserveRoot m hm) j).polynomial y) =
        24 * ((1/4 : ℝ)^4*c.finitePsi ω m) := by
    dsimp [auxiliaryValue, c] at hval
    simp only [CoefficientData.value_one, one_mul] at hval
    linarith
  change (tenGraph _ _ _).polynomial _ = _
  rw [hpoly, hsumPoly]
  simp only [Fintype.card_fin]
  ring

theorem seedTenGraph_lagrangian_lower (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : 2*seedQ ≤ n) :
    1 + (CoefficientData.one seedL seedM).finitePsi ω m / (4^5*(n:ℝ)^4) ≤
      (seedTenGraph ω m hm n hn).lagrangian / alpha 10 := by
  obtain ⟨w, hw, hsum, hpoly⟩ := seedTenGraph_test_weight ω m hm n hn
  have h := (seedTenGraph ω m hm n hn).polynomial_le_mass_pow_lagrangian
    (by norm_num : 0 < 10) hw
  rw [hsum, hpoly] at h
  norm_num [alpha] at *
  linarith

/-- The same explicit point in the scalar weight interface used for localization. -/
theorem seedTenGraph_test_tenWeights (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : 2*seedQ ≤ n) :
    ∃ w : TenWeights (Fin n) (ReserveVertex m),
      w.value (finRotate n) (seedPairEmbedding n hn)
          (seedListedGraph ω m hm) =
        1 + (CoefficientData.one seedL seedM).finitePsi ω m / (4^5*(n:ℝ)^4) := by
  obtain ⟨z, hz, hsum, hpoly⟩ := seedTenGraph_test_weight ω m hm n hn
  let w := tenWeightsOfVertex z hz hsum
  have h := w.polynomial_graph (finRotate n) (seedPairEmbedding n hn) (seedListedGraph ω m hm)
  rw [show w.vertexWeight = z from vertexWeight_tenWeightsOfVertex _ _ _] at h
  change (seedTenGraph ω m hm n hn).polynomial z = _ at h
  rw [hpoly] at h
  refine ⟨w, ?_⟩
  norm_num at h
  linarith

theorem seedTenGraph_lagrangian_gt_alpha (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : 2*seedQ ≤ n) :
    alpha 10 < (seedTenGraph ω m hm n hn).lagrangian := by
  have hpositive := (CoefficientData.one seedL seedM).finitePsi_pos ω m
  have hn0 : (0 : ℝ) < n := by exact_mod_cast seed_n_pos hn
  have hratio := seedTenGraph_lagrangian_lower ω m hm n hn
  have hfrac : 0 < (CoefficientData.one seedL seedM).finitePsi ω m / (4^5*(n:ℝ)^4) := by positivity
  have hgt : 1 < (seedTenGraph ω m hm n hn).lagrangian / alpha 10 := by linarith
  simpa only [one_mul] using (lt_div_iff₀ (alpha_pos (by norm_num : 0 < 10))).mp hgt

end SingleTuran.Endpoint
