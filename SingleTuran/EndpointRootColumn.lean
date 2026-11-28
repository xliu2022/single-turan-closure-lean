/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointResolvent

/-! # Positivity and decay of the actual root inverse column

Signs are derived from the block inverse identities. In particular, no
general assertion that a positive definite inverse is entrywise positive
is used: that assertion would be false.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Matrix Finset

theorem spineMatrix_head_schur (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) :
    Matrix.diagonal (fun _ : Fin 1 => cfDiagonal (ω 0) s) -
      spineCoupling m * (spineMatrix (cfShift ω 1) s m)⁻¹ * (spineCoupling m)ᴴ =
      Matrix.diagonal (fun _ : Fin 1 =>
        cfDiagonal (ω 0) s - cfTruncation (cfShift ω 1) s m) := by
  have hgram : spineCoupling m * (spineMatrix (cfShift ω 1) s m)⁻¹ *
      (spineCoupling m)ᴴ = Matrix.diagonal
        (fun _ : Fin 1 => cfTruncation (cfShift ω 1) s m) := by
    cases m with
    | zero => ext i j; simp [Matrix.mul_apply, cfTruncation, cfPrefix]
    | succ m =>
      rw [spineCoupling_sandwich]
      have hroot : (spineMatrix (cfShift ω 1) s (m + 1))⁻¹ 0 0 =
          cfTruncation (cfShift ω 1) s (m + 1) := by
        simpa only [Fin.mk_zero] using
          spineMatrix_root_inverse (cfShift ω 1) hs (m + 1) (Nat.zero_lt_succ m)
      rw [hroot]
  rw [hgram, Matrix.diagonal_sub]

theorem cfTruncation_pos (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) : 0 < cfTruncation ω s (m + 1) := by
  exact (cfStep_mem_open hs (cfTruncation_mem_tailInterval (cfShift ω 1) hs m) (ω 0)).1

theorem spineMatrix_rootColumn_succ (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (i : Fin (m + 1)) :
    (spineMatrix ω s (m + 2))⁻¹ i.succ 0 =
      cfTruncation ω s (m + 2) * (spineMatrix (cfShift ω 1) s (m + 1))⁻¹ i 0 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => cfDiagonal (ω 0) s)
  let B := spineCoupling (m + 1)
  let D := spineMatrix (cfShift ω 1) s (m + 1)
  have hD : D.PosDef := spineMatrix_posDef _ hs _
  have hS : (A - B * D⁻¹ * Bᴴ).PosDef := by
    rw [spineMatrix_head_schur ω hs (m + 1)]
    apply Matrix.PosDef.diagonal
    intro j
    have h := cfDenominator_gt hs
      (cfTruncation_mem_tailInterval (cfShift ω 1) hs (m + 1)) (ω 0)
    linarith
  have h := inv_fromBlocks_inr_inl A B D hD hS i 0
  rw [← spineMatrix_block ω s (m + 1), Matrix.inv_submatrix_equiv] at h
  simp only [Matrix.submatrix_apply, finHeadEquiv_inr, finHeadEquiv_inl] at h
  rw [h]
  change -(D⁻¹ * Bᴴ * (A - B * D⁻¹ * Bᴴ)⁻¹) i 0 = _
  rw [spineMatrix_head_schur ω hs (m + 1)]
  simp [A, B, D, Matrix.mul_apply, spineCoupling, Matrix.conjTranspose_apply,
    Fin.val_eq_zero_iff, inverse_const_diagonal,
    cfTruncation, cfPrefix, cfStep, one_div, mul_comm]

theorem spineMatrix_rootColumn_bounds_succ (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (i : Fin (m + 1)) :
    0 < (spineMatrix ω s (m + 1))⁻¹ i 0 ∧
      (spineMatrix ω s (m + 1))⁻¹ i 0 ≤ (3 / 4 : ℝ) ^ (i.val + 1) := by
  induction m generalizing ω with
  | zero =>
    have hi : i = 0 := by
      apply Fin.ext
      have hi := i.isLt
      simp only [Fin.val_zero]
      omega
    subst i
    have hroot : (spineMatrix ω s 1)⁻¹ 0 0 = cfTruncation ω s 1 := by
      simpa only [Fin.mk_zero] using spineMatrix_root_inverse ω hs 1 (by omega)
    rw [hroot]
    exact ⟨cfTruncation_pos ω hs 0, by
      simpa using (cfTruncation_mem_tailInterval ω hs 1).2⟩
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have hroot : (spineMatrix ω s (m + 2))⁻¹ 0 0 =
          cfTruncation ω s (m + 2) := by
        simpa only [Fin.mk_zero] using spineMatrix_root_inverse ω hs (m + 2) (by omega)
      rw [hroot]
      exact ⟨cfTruncation_pos ω hs (m + 1), by
        simpa using (cfTruncation_mem_tailInterval ω hs (m + 2)).2⟩
    · rw [spineMatrix_rootColumn_succ ω hs m j]
      obtain ⟨hpos, hbound⟩ := ih (cfShift ω 1) j
      refine ⟨mul_pos (cfTruncation_pos ω hs (m + 1)) hpos, ?_⟩
      calc
        _ ≤ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j.val + 1) :=
          mul_le_mul (cfTruncation_mem_tailInterval ω hs (m + 2)).2 hbound
            hpos.le (by norm_num)
        _ = (3 / 4 : ℝ) ^ (j.succ.val + 1) := by
          simp only [Fin.val_succ, pow_succ]
          ring

theorem spineMatrix_rootColumn_bounds (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) (i : Fin m) :
    0 < (spineMatrix ω s m)⁻¹ i ⟨0, hm⟩ ∧
      (spineMatrix ω s m)⁻¹ i ⟨0, hm⟩ ≤ (3 / 4 : ℝ) ^ (i.val + 1) := by
  cases m with
  | zero => omega
  | succ m => simpa only [Fin.mk_zero] using spineMatrix_rootColumn_bounds_succ ω hs m i

theorem caterpillar_inverse_spine (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (i j : Fin m) :
    (caterpillarMatrix ω s m)⁻¹ (Sum.inl i) (Sum.inl j) =
      (spineMatrix ω s m)⁻¹ i j := by
  rw [caterpillarMatrix_blocks]
  have hD : (Matrix.diagonal (fun _ : Fin m × Fin 14 => s)).PosDef :=
    Matrix.PosDef.diagonal (fun _ => parameter_pos hs)
  have hS : (rawSpineMatrix s m - leafCoupling ω m *
      (Matrix.diagonal (fun _ : Fin m × Fin 14 => s))⁻¹ * (leafCoupling ω m)ᴴ).PosDef := by
    rw [caterpillar_schur_complement]
    exact spineMatrix_posDef ω hs m
  rw [inv_fromBlocks_inl_inl _ _ _ hD hS, caterpillar_schur_complement]

theorem caterpillar_inverse_extra (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (i : Fin m × Fin 14) (j : Fin m) :
    (caterpillarMatrix ω s m)⁻¹ (Sum.inr i) (Sum.inl j) =
      if i.2.val < (ω i.1.val).val + 5 then (spineMatrix ω s m)⁻¹ i.1 j / s else 0 := by
  rw [caterpillarMatrix_blocks]
  have hD : (Matrix.diagonal (fun _ : Fin m × Fin 14 => s)).PosDef :=
    Matrix.PosDef.diagonal (fun _ => parameter_pos hs)
  have hS : (rawSpineMatrix s m - leafCoupling ω m *
      (Matrix.diagonal (fun _ : Fin m × Fin 14 => s))⁻¹ * (leafCoupling ω m)ᴴ).PosDef := by
    rw [caterpillar_schur_complement]
    exact spineMatrix_posDef ω hs m
  rw [inv_fromBlocks_inr_inl _ _ _ hD hS, caterpillar_schur_complement,
    inverse_const_diagonal, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply, leafCoupling,
    Ring.inverse_eq_inv, Pi.inv_apply, star_trivial]
  by_cases hi : i.2.val < (ω i.1.val).val + 5
  · rw [if_pos hi, Finset.sum_eq_single i.1]
    · simp [hi, div_eq_mul_inv, mul_comm]
    · intro k hk hki
      simp [hki]
    · simp
  · rw [if_neg hi]
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hki : k = i.1
    · subst k
      simp [hi]
    · simp [hki]

theorem caterpillar_rootColumn_nonneg (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) (v : CaterpillarVertex m) :
    0 ≤ (caterpillarMatrix ω s m)⁻¹ v (Sum.inl ⟨0, hm⟩) := by
  cases v with
  | inl i =>
    rw [caterpillar_inverse_spine ω hs]
    exact (spineMatrix_rootColumn_bounds ω hs m hm i).1.le
  | inr i =>
    rw [caterpillar_inverse_extra ω hs]
    split_ifs
    · exact div_nonneg (spineMatrix_rootColumn_bounds ω hs m hm i.1).1.le
        (parameter_pos hs).le
    · exact le_rfl

theorem caterpillar_rootColumn_spine_bound (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (caterpillarMatrix ω s m)⁻¹ (Sum.inl i) (Sum.inl ⟨0, hm⟩) ≤
      (3 / 4 : ℝ) ^ (i.val + 1) := by
  rw [caterpillar_inverse_spine ω hs]
  exact (spineMatrix_rootColumn_bounds ω hs m hm i).2

end SingleTuran.Endpoint
