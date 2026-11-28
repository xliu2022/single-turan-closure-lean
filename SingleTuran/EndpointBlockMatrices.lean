/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCFBounds
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Star.Real

/-! # Positive definite block elimination

The two lemmas below expose the precise Schur-complement facts used for the
actual caterpillar matrices. Both follow from mathlib's proved matrix
identities; neither a resolvent identity nor invertibility is postulated.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Matrix

variable {V W : Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

theorem inverse_const_diagonal (V : Type*) [Fintype V] [DecidableEq V] (s : ℝ) :
    (Matrix.diagonal (fun _ : V => s))⁻¹ = Matrix.diagonal (fun _ : V => s⁻¹) := by
  by_cases hs : s = 0
  · simp [hs]
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [hs]

theorem posDef_fromBlocks₂₂ (A : Matrix V V ℝ) (B : Matrix V W ℝ)
    (D : Matrix W W ℝ) (hD : D.PosDef)
    (hS : (A - B * D⁻¹ * Bᴴ).PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).PosDef := by
  letI : Invertible D := hD.isUnit.invertible
  letI : Invertible (A - B * ⅟D * Bᴴ) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact hS.isUnit.invertible
  letI := Matrix.fromBlocks₂₂Invertible A B Bᴴ D
  have hnonneg : (Matrix.fromBlocks A B Bᴴ D).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ A B hD).mpr hS.posSemidef
  exact hnonneg.posDef_iff_isUnit.mpr (isUnit_of_invertible _)

theorem inv_fromBlocks_inl_inl (A : Matrix V V ℝ) (B : Matrix V W ℝ)
    (D : Matrix W W ℝ) (hD : D.PosDef)
    (hS : (A - B * D⁻¹ * Bᴴ).PosDef) (i j : V) :
    (Matrix.fromBlocks A B Bᴴ D)⁻¹ (Sum.inl i) (Sum.inl j) =
      (A - B * D⁻¹ * Bᴴ)⁻¹ i j := by
  letI : Invertible D := hD.isUnit.invertible
  letI : Invertible (A - B * ⅟D * Bᴴ) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact hS.isUnit.invertible
  letI := Matrix.fromBlocks₂₂Invertible A B Bᴴ D
  have h := Matrix.invOf_fromBlocks₂₂_eq A B Bᴴ D
  simp only [Matrix.invOf_eq_nonsing_inv] at h
  exact congrArg (fun M => M (Sum.inl i) (Sum.inl j)) h

theorem inv_fromBlocks_inr_inl (A : Matrix V V ℝ) (B : Matrix V W ℝ)
    (D : Matrix W W ℝ) (hD : D.PosDef)
    (hS : (A - B * D⁻¹ * Bᴴ).PosDef) (i : W) (j : V) :
    (Matrix.fromBlocks A B Bᴴ D)⁻¹ (Sum.inr i) (Sum.inl j) =
      -(D⁻¹ * Bᴴ * (A - B * D⁻¹ * Bᴴ)⁻¹) i j := by
  letI : Invertible D := hD.isUnit.invertible
  letI : Invertible (A - B * ⅟D * Bᴴ) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact hS.isUnit.invertible
  letI := Matrix.fromBlocks₂₂Invertible A B Bᴴ D
  have h := Matrix.invOf_fromBlocks₂₂_eq A B Bᴴ D
  simp only [Matrix.invOf_eq_nonsing_inv] at h
  exact congrArg (fun M => M (Sum.inr i) (Sum.inl j)) h

/-- Separate the first path vertex from the remaining ones. -/
def finHeadEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) (fun i => Sum.inr i)
  left_inv := by
    intro x
    cases x with
    | inl i => have : i = 0 := Subsingleton.elim _ _; subst i; rfl
    | inr i => rfl
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp] theorem finHeadEquiv_inl (m : ℕ) (i : Fin 1) :
    finHeadEquiv m (Sum.inl i) = 0 := rfl

@[simp] theorem finHeadEquiv_inr (m : ℕ) (i : Fin m) :
    finHeadEquiv m (Sum.inr i) = i.succ := rfl

end SingleTuran.Endpoint
