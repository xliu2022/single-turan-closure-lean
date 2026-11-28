/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! # The quadratic maximization in the endpoint construction

The optimizer is constructed from the actual inverse root column. The
rank-one perturbation identity is proved directly, without assuming any
formula for the perturbed inverse. Positivity of coordinates is a separate
property supplied by the caterpillar calculation.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Matrix Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def quadraticValue (Q : Matrix I I ℝ) (z : I → ℝ) : ℝ := z ⬝ᵥ (Q *ᵥ z)

theorem quadratic_complete_square (Q : Matrix I I ℝ) (hQ : Q.IsHermitian)
    (root : I) (β : ℝ) (u z : I → ℝ) (hu : Q *ᵥ u = Pi.single root β) :
    2*β*z root - quadraticValue Q z =
      β*u root - quadraticValue Q (z-u) := by
  have hsym : u ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ (Q *ᵥ u) := by
    simpa using hQ.star_dotProduct_mulVec_comm u z
  have hzu : z ⬝ᵥ (Q *ᵥ u) = β*z root := by
    rw [hu, dotProduct_single]
    ring
  have huu : u ⬝ᵥ (Q *ᵥ u) = β*u root := by
    rw [hu, dotProduct_single]
    ring
  simp only [quadraticValue, mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [hsym, hzu, huu]
  ring

theorem quadratic_upper_bound (Q : Matrix I I ℝ) (hQ : Q.PosSemidef)
    (root : I) (β : ℝ) (u z : I → ℝ) (hu : Q *ᵥ u = Pi.single root β) :
    2*β*z root - quadraticValue Q z ≤ β*u root := by
  rw [quadratic_complete_square Q hQ.isHermitian root β u z hu]
  apply sub_le_self
  simpa [quadraticValue] using hQ.dotProduct_mulVec_nonneg (z-u)

theorem quadratic_attains_bound (Q : Matrix I I ℝ)
    (root : I) (β : ℝ) (u : I → ℝ) (hu : Q *ᵥ u = Pi.single root β) :
    2*β*u root - quadraticValue Q u = β*u root := by
  simp only [quadraticValue, hu, dotProduct_single]
  ring

def rootPerturbation (M : Matrix I I ℝ) (root : I) (ν β : ℝ) : Matrix I I ℝ :=
  ν • M + Matrix.diagonal (Pi.single root (2*β))

omit [Fintype I] in
theorem rootPerturbation_posDef {M : Matrix I I ℝ} (hM : M.PosDef)
    (root : I) {ν β : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β) :
    (rootPerturbation M root ν β).PosDef := by
  apply (hM.smul hν).add_posSemidef
  apply Matrix.PosSemidef.diagonal
  intro i
  by_cases hi : i = root
  · subst i
    simpa using (show 0 ≤ 2*β by positivity)
  · simp [hi]

theorem rootPerturbation_mulVec (M : Matrix I I ℝ) (root : I) (ν β : ℝ) (z : I → ℝ) :
    rootPerturbation M root ν β *ᵥ z =
      ν • (M *ᵥ z) + Pi.single root (2*β*z root) := by
  rw [rootPerturbation, add_mulVec, smul_mulVec]
  congr 1
  ext i
  rw [mulVec_diagonal]
  by_cases hi : i = root
  · subst i
    simp
  · simp [hi]

def inverseRootColumn (M : Matrix I I ℝ) (root : I) : I → ℝ :=
  M⁻¹ *ᵥ Pi.single root 1

theorem inverseRootColumn_root (M : Matrix I I ℝ) (root : I) :
    inverseRootColumn M root root = M⁻¹ root root := by
  simp [inverseRootColumn, Matrix.col]

theorem inverseRootColumn_solves {M : Matrix I I ℝ} (hM : M.PosDef) (root : I) :
    M *ᵥ inverseRootColumn M root = Pi.single root 1 := by
  rw [inverseRootColumn, mulVec_mulVec, M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    one_mulVec]

def quadraticOptimizer (M : Matrix I I ℝ) (root : I) (ν β : ℝ) : I → ℝ :=
  (β / (ν + 2*β*(M⁻¹ root root))) • inverseRootColumn M root

theorem quadraticOptimizer_solves {M : Matrix I I ℝ} (hM : M.PosDef)
    (root : I) {ν β : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β)
    (hξ : 0 ≤ M⁻¹ root root) :
    rootPerturbation M root ν β *ᵥ quadraticOptimizer M root ν β = Pi.single root β := by
  have hden : 0 < ν + 2*β*(M⁻¹ root root) := by positivity
  rw [quadraticOptimizer, mulVec_smul, rootPerturbation_mulVec,
    inverseRootColumn_solves hM, inverseRootColumn_root]
  ext i
  by_cases hi : i = root
  · subst i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, smul_eq_mul]
    field_simp [ne_of_gt hden]
  · simp [hi]

theorem quadraticOptimizer_root (M : Matrix I I ℝ) (root : I) (ν β : ℝ) :
    quadraticOptimizer M root ν β root = β*(M⁻¹ root root)/(ν+2*β*(M⁻¹ root root)) := by
  simp only [quadraticOptimizer, Pi.smul_apply, smul_eq_mul, inverseRootColumn_root]
  ring

theorem quadraticOptimizer_value (M : Matrix I I ℝ) (root : I) (ν β : ℝ) :
    β*quadraticOptimizer M root ν β root = β^2*(M⁻¹ root root)/(ν+2*β*(M⁻¹ root root)) := by
  rw [quadraticOptimizer_root]
  ring

/-- Exact unrestricted maximum of the positive definite quadratic problem. -/
theorem quadratic_maximum {M : Matrix I I ℝ} (hM : M.PosDef)
    (root : I) {ν β : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β)
    (hξ : 0 ≤ M⁻¹ root root) :
    (∀ z : I → ℝ, 2*β*z root - quadraticValue (rootPerturbation M root ν β) z ≤
      β^2*(M⁻¹ root root)/(ν+2*β*(M⁻¹ root root))) ∧
    2*β*quadraticOptimizer M root ν β root -
        quadraticValue (rootPerturbation M root ν β) (quadraticOptimizer M root ν β) =
      β^2*(M⁻¹ root root)/(ν+2*β*(M⁻¹ root root)) := by
  have hQ := rootPerturbation_posDef hM root hν hβ
  have hu := quadraticOptimizer_solves hM root hν hβ hξ
  constructor
  · intro z
    exact (quadratic_upper_bound _ hQ.posSemidef root β _ z hu).trans_eq
      (quadraticOptimizer_value M root ν β)
  · exact (quadratic_attains_bound _ root β _ hu).trans
      (quadraticOptimizer_value M root ν β)

end SingleTuran.Endpoint
