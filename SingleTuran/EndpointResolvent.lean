/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCaterpillar

/-! # The rooted caterpillar resolvent is the finite continued fraction

This is the matrix assertion of Li--Liu--Mubayi, Lemma 2.1(3), for the
explicit `15m`-vertex graph. The leaf block is eliminated by the proved
Schur-complement identity, leaving precisely `spineMatrix`.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Matrix Finset

theorem leafCoupling_gram (ω : ℕ → Digit) (m : ℕ) :
    leafCoupling ω m * (leafCoupling ω m)ᴴ =
      Matrix.diagonal (fun i : Fin m => digitValue (ω i.val)) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    have hterm : ∀ k : Fin m, ∀ l : Fin 14,
        leafCoupling ω m i (k, l) * (leafCoupling ω m)ᴴ (k, l) i =
          if i = k then (if l.val < (ω i.val).val + 5 then 1 else 0) else 0 := by
      intro k l
      simp only [leafCoupling, Matrix.conjTranspose_apply, star_trivial]
      split_ifs <;> simp_all <;> omega
    simp_rw [hterm, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_eq_single i]
    · simpa using sum_attachedSlots (ω i.val)
    · intro k hk hki
      simp [Ne.symm hki]
    · simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro l hl
    simp only [leafCoupling, Matrix.conjTranspose_apply, star_trivial]
    split_ifs with h₁ h₂ h₂ <;> try norm_num
    exact False.elim (hij (h₁.1.trans h₂.1.symm))

theorem caterpillar_schur_complement (ω : ℕ → Digit) (s : ℝ) (m : ℕ) :
    rawSpineMatrix s m - leafCoupling ω m *
      (Matrix.diagonal (fun _ : Fin m × Fin 14 => s))⁻¹ * (leafCoupling ω m)ᴴ =
        spineMatrix ω s m := by
  have hBD : leafCoupling ω m *
      (Matrix.diagonal (fun _ : Fin m × Fin 14 => s))⁻¹ = s⁻¹ • leafCoupling ω m := by
    ext i j
    simp [inverse_const_diagonal, Matrix.mul_diagonal, mul_comm]
  rw [hBD, Matrix.smul_mul, leafCoupling_gram]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [rawSpineMatrix, spineMatrix, cfDiagonal, div_eq_mul_inv, mul_comm] <;> ring
  · simp [rawSpineMatrix, spineMatrix, Matrix.diagonal_apply_ne _ hij]

/-- The actual shifted adjacency matrix is positive definite on the full
parameter interval, with all padding vertices retained. -/
theorem caterpillarMatrix_posDef (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) : (caterpillarMatrix ω s m).PosDef := by
  rw [caterpillarMatrix_blocks]
  apply posDef_fromBlocks₂₂
  · exact Matrix.PosDef.diagonal (fun _ => parameter_pos hs)
  · rw [caterpillar_schur_complement]
    exact spineMatrix_posDef ω hs m

/-- Equality of the root inverse entry with the actual finite continued fraction. -/
theorem caterpillar_root_inverse (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) :
    (caterpillarMatrix ω s m)⁻¹ (Sum.inl ⟨0, hm⟩) (Sum.inl ⟨0, hm⟩) =
      cfTruncation ω s m := by
  rw [caterpillarMatrix_blocks]
  have hD : (Matrix.diagonal (fun _ : Fin m × Fin 14 => s)).PosDef :=
    Matrix.PosDef.diagonal (fun _ => parameter_pos hs)
  have hS : (rawSpineMatrix s m - leafCoupling ω m *
      (Matrix.diagonal (fun _ : Fin m × Fin 14 => s))⁻¹ * (leafCoupling ω m)ᴴ).PosDef := by
    rw [caterpillar_schur_complement]
    exact spineMatrix_posDef ω hs m
  rw [inv_fromBlocks_inl_inl _ _ _ hD hS,
    caterpillar_schur_complement, spineMatrix_root_inverse ω hs m hm]

/-- The root vector form used by the endpoint source. -/
theorem caterpillar_root_resolvent (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (m : ℕ) (hm : 0 < m) :
    let e₀ : CaterpillarVertex m → ℝ := Pi.single (Sum.inl ⟨0, hm⟩) 1
    e₀ ⬝ᵥ ((caterpillarMatrix ω s m)⁻¹ *ᵥ e₀) = cfTruncation ω s m := by
  dsimp
  simpa using caterpillar_root_inverse ω hs m hm

end SingleTuran.Endpoint
