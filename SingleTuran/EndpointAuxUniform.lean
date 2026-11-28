/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCyclicWeights

/-! # A common maximizing weighting for the auxiliary cubics

This is the explicit weighting in Lemma 2.4. It works for every permutation
of a nonempty finite index set, so both cubic maxima are attained at the
same weighting before specializing to the cyclic successor.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

variable (I : Type*) [Fintype I] [Nonempty I]

def uniformAuxWeights (S : ℝ) (hS : 0 ≤ S) : AuxWeights I where
  a := fun _ => S/(3*(Fintype.card I : ℝ))
  b := fun _ => S/(3*(Fintype.card I : ℝ))
  d0 := (S/3)*(1-1/(Fintype.card I : ℝ))
  d := S/(3*(Fintype.card I : ℝ))
  a_nonneg := fun _ => div_nonneg hS (by positivity)
  b_nonneg := fun _ => div_nonneg hS (by positivity)
  d0_nonneg := by
    have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    have hn₁ : (1 : ℝ) ≤ Fintype.card I := by
      exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
    apply mul_nonneg (div_nonneg hS (by norm_num))
    have hdiv : 1/(Fintype.card I : ℝ) ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using hn₁)
    linarith
  d_nonneg := div_nonneg hS (by positivity)

theorem uniformAuxWeights_A (S : ℝ) (hS : 0 ≤ S) :
    (uniformAuxWeights I S hS).A = S/3 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := I)
  simp only [AuxWeights.A, uniformAuxWeights, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  <;> ring

theorem uniformAuxWeights_B (S : ℝ) (hS : 0 ≤ S) :
    (uniformAuxWeights I S hS).B = S/3 := uniformAuxWeights_A I S hS

theorem uniformAuxWeights_S (S : ℝ) (hS : 0 ≤ S) :
    (uniformAuxWeights I S hS).S = S := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := I)
  rw [AuxWeights.S, uniformAuxWeights_A, uniformAuxWeights_B]
  dsimp [uniformAuxWeights]
  field_simp
  <;> ring

theorem uniformAuxWeights_rhoA (S : ℝ) (hS : 0 ≤ S) :
    (uniformAuxWeights I S hS).rhoA = S/(3*(Fintype.card I : ℝ)) := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := I)
  rw [AuxWeights.rhoA, uniformAuxWeights_A]
  dsimp [uniformAuxWeights]
  field_simp
  <;> ring

theorem uniformAuxWeights_rhoB (S : ℝ) (hS : 0 ≤ S) :
    (uniformAuxWeights I S hS).rhoB = S/(3*(Fintype.card I : ℝ)) :=
  uniformAuxWeights_rhoA I S hS

theorem uniformAuxWeights_zeta1 (S : ℝ) (hS : 0 ≤ S) :
    (uniformAuxWeights I S hS).zeta1 = 0 := by
  rw [AuxWeights.zeta1, uniformAuxWeights_rhoB]
  simp [uniformAuxWeights]

theorem uniformAuxWeights_zeta2 (σ : Equiv.Perm I) (S : ℝ) (hS : 0 ≤ S) :
    (uniformAuxWeights I S hS).zeta2 σ = 0 := by
  rw [AuxWeights.zeta2, uniformAuxWeights_rhoA]
  simp [uniformAuxWeights]

theorem uniformAuxWeights_P1 (S : ℝ) (hS : 0 ≤ S) :
    (uniformAuxWeights I S hS).P1 = S^3/27 := by
  rw [AuxWeights.P1_decomposition, uniformAuxWeights_A, uniformAuxWeights_S,
    uniformAuxWeights_zeta1]
  ring

theorem uniformAuxWeights_P2 (σ : Equiv.Perm I) (S : ℝ) (hS : 0 ≤ S) :
    (uniformAuxWeights I S hS).P2 σ = S^3/27 := by
  rw [AuxWeights.P2_decomposition, uniformAuxWeights_B, uniformAuxWeights_S,
    uniformAuxWeights_zeta2]
  ring

end SingleTuran.Endpoint
