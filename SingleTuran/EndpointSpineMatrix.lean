/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointBlockMatrices
public import SingleTuran.EndpointCF

/-! # Exact elimination along the finite spine

The matrix has diagonal `s - d_i / s` and the two adjacent off-diagonals
equal to `-1`. Positive definiteness and its inverse's root entry are proved
together by finite Schur-complement induction.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Matrix Finset

def spineAdjacent {m : ℕ} (i j : Fin m) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

instance {m : ℕ} : DecidableRel (@spineAdjacent m) := by
  intro i j
  unfold spineAdjacent
  infer_instance

theorem spineAdjacent_symm {m : ℕ} {i j : Fin m} :
    spineAdjacent i j ↔ spineAdjacent j i := or_comm

@[simp] theorem spineAdjacent_self {m : ℕ} (i : Fin m) : ¬spineAdjacent i i := by
  simp [spineAdjacent]

noncomputable def spineAdjacency (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if spineAdjacent i j then 1 else 0

noncomputable def spineMatrix (ω : ℕ → Digit) (s : ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i => cfDiagonal (ω i.val) s) - spineAdjacency m

noncomputable def spineCoupling (m : ℕ) : Matrix (Fin 1) (Fin m) ℝ :=
  fun _ j => if j.val = 0 then -1 else 0

@[simp] theorem spineMatrix_diag (ω : ℕ → Digit) (s : ℝ) (m : ℕ) (i : Fin m) :
    spineMatrix ω s m i i = cfDiagonal (ω i.val) s := by
  simp [spineMatrix, spineAdjacency]

theorem spineMatrix_zero_succ (ω : ℕ → Digit) (s : ℝ) (m : ℕ) (j : Fin m) :
    spineMatrix ω s (m + 1) 0 j.succ = spineCoupling m 0 j := by
  by_cases hj : j.val = 0 <;>
    simp [spineMatrix, spineAdjacency, spineAdjacent, spineCoupling, hj,
      Ne.symm (Fin.succ_ne_zero j)]

theorem spineMatrix_succ_zero (ω : ℕ → Digit) (s : ℝ) (m : ℕ) (i : Fin m) :
    spineMatrix ω s (m + 1) i.succ 0 = spineCoupling m 0 i := by
  by_cases hi : i.val = 0 <;>
    simp [spineMatrix, spineAdjacency, spineAdjacent, spineCoupling, hi,
      Fin.succ_ne_zero]

theorem spineMatrix_succ_succ (ω : ℕ → Digit) (s : ℝ) (m : ℕ) (i j : Fin m) :
    spineMatrix ω s (m + 1) i.succ j.succ =
      spineMatrix (cfShift ω 1) s m i j := by
  have hadj : spineAdjacent i.succ j.succ ↔ spineAdjacent i j := by
    unfold spineAdjacent
    simp only [Fin.val_succ]
    omega
  simp [spineMatrix, spineAdjacency, Matrix.diagonal_apply, hadj, cfShift, Nat.add_comm]

theorem spineMatrix_block (ω : ℕ → Digit) (s : ℝ) (m : ℕ) :
    (spineMatrix ω s (m + 1)).submatrix (finHeadEquiv m) (finHeadEquiv m) =
      Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 1 => cfDiagonal (ω 0) s))
        (spineCoupling m) (spineCoupling m)ᴴ (spineMatrix (cfShift ω 1) s m) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [Subsingleton.elim i j]
    | inr j =>
      simpa [spineCoupling] using spineMatrix_zero_succ ω s m j
  | inr i =>
    cases j with
    | inl j =>
      simpa [spineCoupling] using spineMatrix_succ_zero ω s m i
    | inr j => simpa using spineMatrix_succ_succ ω s m i j

theorem spineCoupling_sandwich (m : ℕ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    spineCoupling (m + 1) * M * (spineCoupling (m + 1))ᴴ =
      Matrix.diagonal (fun _ : Fin 1 => M 0 0) := by
  ext i j
  simp [Matrix.mul_apply, spineCoupling, Fin.val_eq_zero_iff, Subsingleton.elim i j]

/-- The exact finite-path resolvent, including positive definiteness. -/
theorem spineMatrix_posDef_and_root (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) :
    (spineMatrix ω s m).PosDef ∧
      ∀ hm : 0 < m, (spineMatrix ω s m)⁻¹ ⟨0, hm⟩ ⟨0, hm⟩ =
        cfTruncation ω s m := by
  induction m generalizing ω with
  | zero =>
    constructor
    · apply Matrix.PosDef.of_dotProduct_mulVec_pos
      · ext i
        exact Fin.elim0 i
      · intro x hx
        exact False.elim (hx (funext fun i => Fin.elim0 i))
    · intro hm
      omega
  | succ m ih =>
    let A : Matrix (Fin 1) (Fin 1) ℝ :=
      Matrix.diagonal (fun _ => cfDiagonal (ω 0) s)
    let B := spineCoupling m
    let D := spineMatrix (cfShift ω 1) s m
    obtain ⟨hD, hroot⟩ := ih (cfShift ω 1)
    have hBD : B * D⁻¹ * Bᴴ =
        Matrix.diagonal (fun _ : Fin 1 => cfTruncation (cfShift ω 1) s m) := by
      cases m with
      | zero =>
        ext i j
        simp [B, D, spineCoupling, Matrix.mul_apply, cfTruncation, cfPrefix]
      | succ m =>
        dsimp [B, D]
        rw [spineCoupling_sandwich]
        have hr : (spineMatrix (cfShift ω 1) s (m + 1))⁻¹ 0 0 =
            cfTruncation (cfShift ω 1) s (m + 1) := by
          simpa only [Fin.mk_zero] using hroot (Nat.zero_lt_succ m)
        rw [hr]
    have hS : A - B * D⁻¹ * Bᴴ = Matrix.diagonal
        (fun _ : Fin 1 => cfDiagonal (ω 0) s - cfTruncation (cfShift ω 1) s m) := by
      rw [hBD]
      exact Matrix.diagonal_sub _ _
    have hSP : (A - B * D⁻¹ * Bᴴ).PosDef := by
      rw [hS]
      apply Matrix.PosDef.diagonal
      intro i
      have h := cfDenominator_gt hs
        (cfTruncation_mem_tailInterval (cfShift ω 1) hs m) (ω 0)
      linarith
    have hblock := posDef_fromBlocks₂₂ A B D hD hSP
    have hfull : (spineMatrix ω s (m + 1)).PosDef := by
      rw [← spineMatrix_block ω s m] at hblock
      have h := hblock.submatrix (finHeadEquiv m).symm.injective
      have heq (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
          (M.submatrix (finHeadEquiv m) (finHeadEquiv m)).submatrix
            (finHeadEquiv m).symm (finHeadEquiv m).symm = M := by
        ext i j
        simp
      rwa [heq] at h
    refine ⟨hfull, ?_⟩
    intro hm
    have hentry := inv_fromBlocks_inl_inl A B D hD hSP 0 0
    rw [← spineMatrix_block ω s m, Matrix.inv_submatrix_equiv] at hentry
    have hinv : (A - B * D⁻¹ * Bᴴ)⁻¹ 0 0 = cfTruncation ω s (m + 1) := by
      rw [hS]
      simp [Matrix.inv_diagonal, cfTruncation, cfPrefix, cfStep,
        Ring.inverse_eq_inv, one_div]
    simpa only [Matrix.submatrix_apply, finHeadEquiv_inl, Fin.mk_zero] using hentry.trans hinv

theorem spineMatrix_posDef (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) : (spineMatrix ω s m).PosDef :=
  (spineMatrix_posDef_and_root ω hs m).1

theorem spineMatrix_root_inverse (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) :
    (spineMatrix ω s m)⁻¹ ⟨0, hm⟩ ⟨0, hm⟩ = cfTruncation ω s m :=
  (spineMatrix_posDef_and_root ω hs m).2 hm

end SingleTuran.Endpoint
