/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointReserves
public import SingleTuran.EndpointSqrtBounds
public import SingleTuran.EndpointWeightedMaximum

/-! # The actual finite-caterpillar optimizer

All positivity and feasibility hypotheses of the abstract quadratic lemma
are discharged using the proved inverse root-column formulas. The output
is an attained maximum over the true four-class weight space.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Matrix Finset
open scoped BigOperators

theorem quadraticOptimizer_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (root : I) (ν β : ℝ) (v : I) :
    quadraticOptimizer M root ν β v =
      (β/(ν+2*β*(M⁻¹ root root)))*(M⁻¹ v root) := by
  simp [quadraticOptimizer, inverseRootColumn, Matrix.col]

theorem caterpillar_optimizer_feasible (ω : ℕ → Digit) {s ν β : ℝ}
    (hs : s ∈ parameterInterval) (hν : 0 < ν) (hβ : 0 ≤ β)
    (hratio : β/ν ≤ (1/16384 : ℝ)) (m : ℕ) (hm : 0 < m) :
    let u := quadraticOptimizer (reserveMatrix ω s m) (reserveRoot m hm) ν β
    (∀ v, 0 ≤ u v) ∧ (∑ v, Real.sqrt (u v)) < 1 ∧
      (∀ k : Fin 4, u (Sum.inr k)=0) := by
  let M := reserveMatrix ω s m
  let root := reserveRoot m hm
  let c := β/(ν+2*β*(M⁻¹ root root))
  have hξ : 0 ≤ M⁻¹ root root := reserve_rootColumn_nonneg ω hs m hm root
  have hden : 0 < ν+2*β*(M⁻¹ root root) := by positivity
  have hc : 0 ≤ c := div_nonneg hβ hden.le
  have hcle : c ≤ (1/16384 : ℝ) := by
    apply le_trans _ hratio
    exact div_le_div_of_nonneg_left hβ hν (by nlinarith [mul_nonneg hβ hξ])
  let u := quadraticOptimizer M root ν β
  have hu (v : ReserveVertex m) : u v=c*(M⁻¹ v root) :=
    quadraticOptimizer_apply M root ν β v
  have hunonneg (v : ReserveVertex m) : 0 ≤ u v := by
    rw [hu]
    exact mul_nonneg hc (reserve_rootColumn_nonneg ω hs m hm v)
  have hspine (i : Fin m) : u (Sum.inl (Sum.inl i)) ≤
      (1/16384 : ℝ)*(3/4 : ℝ)^(i.val+1) := by
    rw [hu]
    exact (mul_le_mul_of_nonneg_left (reserve_rootColumn_spine_bound ω hs m hm i) hc).trans
      (mul_le_mul_of_nonneg_right hcle (by positivity))
  have hsone : 1 ≤ s := by have h := hs.1; norm_num [parameterInterval] at h; linarith
  have hleaf (i : Fin m) (k : Fin 14) :
      u (Sum.inl (Sum.inr (i,k))) ≤ u (Sum.inl (Sum.inl i)) := by
    rw [hu, hu, reserve_rootColumn_extra ω hs m hm (i,k)]
    split_ifs
    · exact mul_le_mul_of_nonneg_left
        (div_le_self (reserve_rootColumn_nonneg ω hs m hm _) hsone) hc
    · simpa only [mul_zero, hu] using hunonneg (Sum.inl (Sum.inl i))
  have hreserve (k : Fin 4) : u (Sum.inr k)=0 := by
    rw [hu, reserve_rootColumn_reserve ω hs m hm k, mul_zero]
  exact ⟨hunonneg, padded_sqrt_sum_lt_one u hspine hleaf hreserve, hreserve⟩

/-- Proposition 2.2's finite maximum formula, at explicit scalar coefficient
parameters. Bounds on the repeated-list coefficient sums are supplied by
the coefficient module. No matrix or maximizing-weight assertion is assumed. -/
theorem caterpillar_weighted_maximum (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    {μ₁ μ₂ γ ν β : ℝ} (hγ : 0 ≤ γ) (hν : 0 < ν) (hβ : 0 ≤ β)
    (hs : γ/ν ∈ parameterInterval) (hratio : β/ν ≤ (1/16384 : ℝ))
    (hpenalty : 0 ≤ min μ₁ μ₂ - 90*β - 144*(γ+3*β+16*ν)) :
    (∀ y : FourWeights (ReserveVertex m),
      y.weightedPolynomial ((reserveCaterpillar ω m).adjMatrix ℝ) (reserveRoot m hm) μ₁ μ₂ γ ν β ≤
        μ₁+μ₂+γ+β^2*cfTruncation ω (γ/ν) m/(ν+2*β*cfTruncation ω (γ/ν) m)) ∧
    (∃ y : FourWeights (ReserveVertex m),
      y.weightedPolynomial ((reserveCaterpillar ω m).adjMatrix ℝ) (reserveRoot m hm) μ₁ μ₂ γ ν β =
        μ₁+μ₂+γ+β^2*cfTruncation ω (γ/ν) m/(ν+2*β*cfTruncation ω (γ/ν) m)) := by
  let M := reserveMatrix ω (γ/ν) m
  let root := reserveRoot m hm
  let u := quadraticOptimizer M root ν β
  have hM : M.PosDef := reserveMatrix_posDef ω hs m
  have hξ : 0 ≤ M⁻¹ root root := reserve_rootColumn_nonneg ω hs m hm root
  have hQeq : optimizerMatrix ((reserveCaterpillar ω m).adjMatrix ℝ) root γ ν β =
      rootPerturbation M root ν β :=
    optimizerMatrix_eq_rootPerturbation _ root γ ν β hν.ne'
  have hQ : (optimizerMatrix ((reserveCaterpillar ω m).adjMatrix ℝ) root γ ν β).PosSemidef := by
    rw [hQeq]
    exact (rootPerturbation_posDef hM root hν hβ).posSemidef
  have hu : optimizerMatrix ((reserveCaterpillar ω m).adjMatrix ℝ) root γ ν β *ᵥ u =
      Pi.single root β := by
    rw [hQeq]
    exact quadraticOptimizer_solves hM root hν hβ hξ
  obtain ⟨hunonneg, hsum, hreserve⟩ := caterpillar_optimizer_feasible ω hs hν hβ hratio m hm
  have hresult := weightedMaximum_of_solution (reserveCaterpillar ω m)
    (reserveCaterpillar_degree_le_sixteen ω m) root hγ hν.le hβ hpenalty hQ u hu
    hunonneg hsum.le hreserve
  have hvalue : β*u root = β^2*cfTruncation ω (γ/ν) m/(ν+2*β*cfTruncation ω (γ/ν) m) := by
    rw [quadraticOptimizer_value, reserve_root_inverse ω hs m hm]
  simpa only [hvalue] using hresult

end SingleTuran.Endpoint
