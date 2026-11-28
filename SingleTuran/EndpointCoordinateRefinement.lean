/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointProductDeviation
public import SingleTuran.EndpointNumerical

/-! # The refined coordinates and four-vertex products

The scalar feedback estimate is converted here into statements about the
actual auxiliary coordinates and the selected four-vertex blocks.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint.AuxWeights

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] (y : AuxWeights I)

theorem refined_relative_coordinates (σ : Equiv.Perm I) (hσ : CyclicPermutation σ)
    (hS : 3 ≤ y.S) (hsmall : y.deficit σ < y.height^3/28)
    {Q : ℝ} (hQ : (1000000000 : ℝ) ≤ Q)
    (hn : 2*Q ≤ (Fintype.card I : ℝ))
    (hΔ : y.deficit σ ≤ 65*Q/(Fintype.card I : ℝ)^5) :
    ∀ i, |y.a i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤
        26*Real.sqrt Q/(Fintype.card I : ℝ) ∧
      |y.b i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤
        26*Real.sqrt Q/(Fintype.card I : ℝ) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hnpos : (0 : ℝ) < Fintype.card I := by linarith
  have hnreal : (2 : ℝ) ≤ Fintype.card I := by linarith
  have hncard : 2 ≤ Fintype.card I := by exact_mod_cast hnreal
  have hconvert := coordinate_error_of_deficit hQ0 hnpos (y.deficit_nonneg σ) hΔ
  intro i
  have hcoord := y.relative_coordinates_le_cyclic σ hσ hS hncard hsmall i
  exact ⟨hcoord.1.trans hconvert, hcoord.2.trans hconvert⟩

theorem refined_coordinate_upper (σ : Equiv.Perm I) (hσ : CyclicPermutation σ)
    (hS : 3 ≤ y.S) (hsmall : y.deficit σ < y.height^3/28)
    {Q : ℝ} (hQ : (1000000000 : ℝ) ≤ Q)
    (hn : 2*Q ≤ (Fintype.card I : ℝ))
    (hΔ : y.deficit σ ≤ 65*Q/(Fintype.card I : ℝ)^5) :
    ∀ i, y.a i ≤ (11/10 : ℝ)*y.S/(3*(Fintype.card I : ℝ)) ∧
      y.b i ≤ (11/10 : ℝ)*y.S/(3*(Fintype.card I : ℝ)) := by
  have hcoord := y.refined_relative_coordinates σ hσ hS hsmall hQ hn hΔ
  have htol := relative_coordinate_tolerance hQ hn
  have hcoord' : ∀ i,
      |y.a i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤ (1/10 : ℝ) ∧
      |y.b i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤ (1/10 : ℝ) := by
    intro i
    have h := hcoord i
    constructor <;> linarith [h.1, h.2]
  intro i
  have h := y.relative_coordinates_upper (by linarith) hcoord' i
  constructor
  · calc
      _ ≤ (1+(1/10 : ℝ))*(y.S/(3*(Fintype.card I : ℝ))) := h.1
      _ = _ := by ring
  · calc
      _ ≤ (1+(1/10 : ℝ))*(y.S/(3*(Fintype.card I : ℝ))) := h.2
      _ = _ := by ring

theorem refined_pairProduct_relative (σ : Equiv.Perm I) (hσ : CyclicPermutation σ)
    (hS : 3 ≤ y.S) (hsmall : y.deficit σ < y.height^3/28)
    {Q : ℝ} (hQ : (1000000000 : ℝ) ≤ Q)
    (hn : 2*Q ≤ (Fintype.card I : ℝ))
    (hΔ : y.deficit σ ≤ 65*Q/(Fintype.card I : ℝ)^5)
    (q : J × Bool ↪ I) (j : J) :
    |y.pairProduct q j/(y.S/(3*(Fintype.card I : ℝ)))^4-1| ≤
        130*Real.sqrt Q/(Fintype.card I : ℝ) ∧
      |y.pairProduct q j/(y.S/(3*(Fintype.card I : ℝ)))^4-1| < (1/400 : ℝ) := by
  have hnpos : (0 : ℝ) < Fintype.card I := by linarith
  have hcoord := y.refined_relative_coordinates σ hσ hS hsmall hQ hn hΔ
  have htol := relative_coordinate_tolerance hQ hn
  have hraw := y.pairProduct_relative_le q (by positivity) htol.le hcoord j
  have hbound : |y.pairProduct q j/(y.S/(3*(Fintype.card I : ℝ)))^4-1| ≤
      130*Real.sqrt Q/(Fintype.card I : ℝ) := by
    calc
      _ ≤ 5*(26*Real.sqrt Q/(Fintype.card I : ℝ)) := hraw
      _ = _ := by ring
  exact ⟨hbound, hbound.trans_lt (relative_product_tolerance hQ hn)⟩

end SingleTuran.Endpoint.AuxWeights
