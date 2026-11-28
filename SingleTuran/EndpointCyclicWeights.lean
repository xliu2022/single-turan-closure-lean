/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointScalar
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

/-! # The two auxiliary cubic weight polynomials

The total mass is arbitrary. These are the displayed `P₁`, `P₂`, `ζ`, and
`Δ` from the endpoint source, with the successor represented by a finite
permutation. The literal hypergraphs are supplied separately.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

structure AuxWeights (I : Type*) [Fintype I] where
  a : I → ℝ
  b : I → ℝ
  d0 : ℝ
  d : ℝ
  a_nonneg : ∀ i, 0 ≤ a i
  b_nonneg : ∀ i, 0 ≤ b i
  d0_nonneg : 0 ≤ d0
  d_nonneg : 0 ≤ d

namespace AuxWeights

variable {I : Type*} [Fintype I] (y : AuxWeights I)

def A : ℝ := ∑ i, y.a i
def B : ℝ := ∑ i, y.b i
def S : ℝ := y.A + y.B + y.d0 + y.d
def P1 : ℝ := ∑ i, y.a i * (y.b i + y.d0) * (y.B - y.b i + y.d)
def P2 (σ : Equiv.Perm I) : ℝ :=
  ∑ i, y.b i * (y.a (σ i) + y.d0) * (y.A - y.a (σ i) + y.d)
def rhoA : ℝ := (y.A + y.d - y.d0) / 2
def rhoB : ℝ := (y.B + y.d - y.d0) / 2
def zeta1 : ℝ := ∑ i, y.a i * (y.b i - y.rhoB)^2
def zeta2 (σ : Equiv.Perm I) : ℝ := ∑ i, y.b i * (y.a (σ i) - y.rhoA)^2
def zeta (σ : Equiv.Perm I) : ℝ := y.zeta1 + y.zeta2 σ
def deficit (σ : Equiv.Perm I) : ℝ := 2*y.S^3/27 - y.P1 - y.P2 σ
def height : ℝ := max 0 (max y.rhoA y.rhoB)

theorem A_nonneg : 0 ≤ y.A := sum_nonneg fun i _ => y.a_nonneg i
theorem B_nonneg : 0 ≤ y.B := sum_nonneg fun i _ => y.b_nonneg i
theorem S_nonneg : 0 ≤ y.S := by
  dsimp [S]
  linarith [y.A_nonneg, y.B_nonneg, y.d0_nonneg, y.d_nonneg]
theorem A_le_S : y.A ≤ y.S := by
  dsimp [S]
  linarith [y.B_nonneg, y.d0_nonneg, y.d_nonneg]
theorem B_le_S : y.B ≤ y.S := by
  dsimp [S]
  linarith [y.A_nonneg, y.d0_nonneg, y.d_nonneg]
theorem AB_le_S : y.A+y.B ≤ y.S := by
  dsimp [S]
  linarith [y.d0_nonneg, y.d_nonneg]
theorem a_le_A (i : I) : y.a i ≤ y.A := by
  classical
  exact single_le_sum (fun j _ => y.a_nonneg j) (mem_univ i)
theorem b_le_B (i : I) : y.b i ≤ y.B := by
  classical
  exact single_le_sum (fun j _ => y.b_nonneg j) (mem_univ i)
theorem a_le_S (i : I) : y.a i ≤ y.S := (y.a_le_A i).trans y.A_le_S
theorem b_le_S (i : I) : y.b i ≤ y.S := (y.b_le_B i).trans y.B_le_S

theorem P1_nonneg : 0 ≤ y.P1 := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (y.a_nonneg i) (add_nonneg (y.b_nonneg i) y.d0_nonneg))
    (by linarith [y.b_le_B i, y.d_nonneg])

theorem P2_nonneg (σ : Equiv.Perm I) : 0 ≤ y.P2 σ := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (y.b_nonneg i) (add_nonneg (y.a_nonneg (σ i)) y.d0_nonneg))
    (by linarith [y.a_le_A (σ i), y.d_nonneg])

theorem zeta1_nonneg : 0 ≤ y.zeta1 :=
  sum_nonneg fun i _ => mul_nonneg (y.a_nonneg i) (sq_nonneg _)
theorem zeta2_nonneg (σ : Equiv.Perm I) : 0 ≤ y.zeta2 σ :=
  sum_nonneg fun i _ => mul_nonneg (y.b_nonneg i) (sq_nonneg _)
theorem zeta_nonneg (σ : Equiv.Perm I) : 0 ≤ y.zeta σ :=
  add_nonneg y.zeta1_nonneg (y.zeta2_nonneg σ)

theorem P1_decomposition : y.P1 = y.A*(y.S-y.A)^2/4 - y.zeta1 := by
  unfold P1 zeta1
  calc
    _ = ∑ i, (y.a i*((y.S-y.A)^2/4) - y.a i*(y.b i-y.rhoB)^2) := by
      apply sum_congr rfl
      intro i _
      dsimp [S, rhoB]
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul]; dsimp [A]; ring

theorem P2_decomposition (σ : Equiv.Perm I) :
    y.P2 σ = y.B*(y.S-y.B)^2/4 - y.zeta2 σ := by
  unfold P2 zeta2
  calc
    _ = ∑ i, (y.b i*((y.S-y.B)^2/4) - y.b i*(y.a (σ i)-y.rhoA)^2) := by
      apply sum_congr rfl
      intro i _
      dsimp [S, rhoA]
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul]; dsimp [B]; ring

theorem P1_le_cubic : y.P1 ≤ y.S^3/27 := by
  rw [y.P1_decomposition]
  exact (sub_le_self _ y.zeta1_nonneg).trans (cubic_cap y.A_nonneg y.A_le_S)

theorem P2_le_cubic (σ : Equiv.Perm I) : y.P2 σ ≤ y.S^3/27 := by
  rw [y.P2_decomposition σ]
  exact (sub_le_self _ (y.zeta2_nonneg σ)).trans (cubic_cap y.B_nonneg y.B_le_S)

theorem deficit_decomposition (σ : Equiv.Perm I) :
    y.deficit σ = y.zeta σ +
      ((y.A-y.S/3)^2*(4*y.S/3-y.A) + (y.B-y.S/3)^2*(4*y.S/3-y.B))/4 := by
  unfold deficit zeta
  rw [y.P1_decomposition, y.P2_decomposition]
  ring

/-- The quantitative deficit estimate (2.6), before division by the mass. -/
theorem deficit_ge_deviation (σ : Equiv.Perm I) :
    y.S/12*((y.A-y.S/3)^2+(y.B-y.S/3)^2) ≤ y.deficit σ-y.zeta σ := by
  rw [y.deficit_decomposition]
  have ha := mul_nonneg (sq_nonneg (y.A-y.S/3)) (sub_nonneg.mpr y.A_le_S)
  have hb := mul_nonneg (sq_nonneg (y.B-y.S/3)) (sub_nonneg.mpr y.B_le_S)
  nlinarith

theorem zeta_le_deficit (σ : Equiv.Perm I) : y.zeta σ ≤ y.deficit σ := by
  have h := y.deficit_ge_deviation σ
  have hn : 0 ≤ y.S/12*((y.A-y.S/3)^2+(y.B-y.S/3)^2) :=
    mul_nonneg (div_nonneg y.S_nonneg (by norm_num))
      (add_nonneg (sq_nonneg (y.A-y.S/3)) (sq_nonneg (y.B-y.S/3)))
  linarith

theorem deficit_nonneg (σ : Equiv.Perm I) : 0 ≤ y.deficit σ :=
  (y.zeta_nonneg σ).trans (y.zeta_le_deficit σ)

theorem deviations_le (σ : Equiv.Perm I) (hS : 0 < y.S) :
    (y.A-y.S/3)^2+(y.B-y.S/3)^2 ≤ 12*y.deficit σ/y.S := by
  apply (le_div_iff₀ hS).mpr
  have h := y.deficit_ge_deviation σ
  have hz := y.zeta_nonneg σ
  nlinarith

theorem rho_difference_bound (σ : Equiv.Perm I) (hS : 0 < y.S) :
    (y.rhoA-y.rhoB)^2 ≤ 6*y.deficit σ/y.S := by
  have h := y.deviations_le σ hS
  have hs := sq_nonneg ((y.A-y.S/3)+(y.B-y.S/3))
  have heq : (y.rhoA-y.rhoB)^2 = (y.A-y.B)^2/4 := by
    dsimp [rhoA, rhoB]
    ring
  rw [heq]
  calc
    _ ≤ ((y.A-y.S/3)^2+(y.B-y.S/3)^2)/2 := by nlinarith
    _ ≤ (12*y.deficit σ/y.S)/2 := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

theorem height_nonneg : 0 ≤ y.height := le_max_left _ _
theorem rhoA_le_height : y.rhoA ≤ y.height := (le_max_left _ _).trans (le_max_right _ _)
theorem rhoB_le_height : y.rhoB ≤ y.height := (le_max_right _ _).trans (le_max_right _ _)

theorem height_le_half_mass : y.height ≤ y.S/2 := by
  apply max_le (div_nonneg y.S_nonneg (by norm_num))
  apply max_le
  · dsimp [rhoA, S]
    linarith [y.B_nonneg, y.d0_nonneg]
  · dsimp [rhoB, S]
    linarith [y.A_nonneg, y.d0_nonneg]

theorem height_eq_rho (hh : 0 < y.height) : y.height = y.rhoA ∨ y.height = y.rhoB := by
  unfold height at hh ⊢
  rcases le_total y.rhoA y.rhoB with hab | hba
  · right
    rw [max_eq_right hab] at hh ⊢
    exact max_eq_right ((lt_max_iff.mp hh).resolve_left (lt_irrefl 0)).le
  · left
    rw [max_eq_left hba] at hh ⊢
    exact max_eq_right ((lt_max_iff.mp hh).resolve_left (lt_irrefl 0)).le

end AuxWeights
end SingleTuran.Endpoint
