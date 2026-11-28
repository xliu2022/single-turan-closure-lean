/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointWeightedUpper
public import SingleTuran.EndpointRealization

/-! # Attaining the weighted maximum

The hypotheses here describe a concrete solution of a positive quadratic
system. The conclusion is a true maximum over all four-class weightings,
including an explicit feasible optimizer built with reserve indices.
The caterpillar module supplies all matrix and coordinate hypotheses.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Matrix Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem weightedMaximum_of_solution
    (G : SimpleGraph (I ⊕ Fin 4)) [DecidableRel G.Adj]
    (hdegree : ∀ i, G.degree i ≤ 16) (root : I ⊕ Fin 4)
    {μ₁ μ₂ γ ν β : ℝ} (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (hpenalty : 0 ≤ min μ₁ μ₂ - 90*β - 144*(γ+3*β+16*ν))
    (hQ : (optimizerMatrix (G.adjMatrix ℝ) root γ ν β).PosSemidef)
    (u : I ⊕ Fin 4 → ℝ)
    (hu : optimizerMatrix (G.adjMatrix ℝ) root γ ν β *ᵥ u = Pi.single root β)
    (hunonneg : ∀ i, 0 ≤ u i)
    (hsum : (∑ i, Real.sqrt (u i)) ≤ 1)
    (hreserve : ∀ k : Fin 4, u (Sum.inr k)=0) :
    (∀ y : FourWeights (I ⊕ Fin 4),
      y.weightedPolynomial (G.adjMatrix ℝ) root μ₁ μ₂ γ ν β ≤ μ₁+μ₂+γ+β*u root) ∧
    (∃ y : FourWeights (I ⊕ Fin 4),
      y.weightedPolynomial (G.adjMatrix ℝ) root μ₁ μ₂ γ ν β = μ₁+μ₂+γ+β*u root) := by
  have hA : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  constructor
  · intro y
    have hpoly := weightedPolynomial_le_quadratic G hdegree y root hγ hν hβ hpenalty
    have hquad := quadratic_upper_bound _ hQ root β u y.z hu
    linarith
  · let u₀ : I → ℝ := fun i => u (Sum.inl i)
    have hsum₀ : (∑ i, Real.sqrt (u₀ i)) ≤ 1 := by
      simpa [Fintype.sum_sum_type, hreserve, u₀] using hsum
    let y := balancedWeights u₀ hsum₀
    have hyz : y.z=u := by
      rw [balancedWeights.z_eq u₀ hsum₀ (fun i => hunonneg (Sum.inl i))]
      ext i
      cases i with
      | inl i => rfl
      | inr k => exact (hreserve k).symm
    have hyw : y.w=0 := balancedWeights.w_eq u₀ hsum₀ (fun i => hunonneg (Sum.inl i))
    have hyt := balancedWeights.totals u₀ hsum₀
    have hyg := balancedWeights.stabilizers_eq_one u₀ hsum₀
    refine ⟨y, ?_⟩
    rw [weightedPolynomial_eq_balanced _ hA y root μ₁ μ₂ γ ν β hyt hyg.1 hyg.2.1 hyw, hyz]
    have hvalue := quadratic_attains_bound _ root β u hu
    linarith

end SingleTuran.Endpoint
