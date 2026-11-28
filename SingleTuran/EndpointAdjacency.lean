/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointQuadratic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Algebra.BigOperators.Field

/-! # A degree bound for the actual adjacency quadratic form

The finite-sum proof of `|xᵀAx| ≤ Δ ∑xᵢ²` avoids introducing an
operator-norm or spectral-radius dependency into the endpoint optimizer.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Matrix Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] (G : SimpleGraph I) [DecidableRel G.Adj]

theorem sum_adj_const (i : I) (a : ℝ) :
    (∑ j, if G.Adj i j then a else 0) = (G.degree i : ℝ)*a := by
  rw [← sum_filter]
  simp [← G.neighborFinset_eq_filter]

theorem sum_adj_squares (x : I → ℝ) :
    (∑ i, ∑ j, if G.Adj i j then ((x i)^2+(x j)^2)/2 else 0) =
      ∑ i, (G.degree i : ℝ)*(x i)^2 := by
  have hrow : (∑ i, ∑ j, if G.Adj i j then (x i)^2 else 0) =
      ∑ i, (G.degree i : ℝ)*(x i)^2 := by
    apply sum_congr rfl
    intro i _
    exact sum_adj_const G i ((x i)^2)
  have hcol : (∑ i, ∑ j, if G.Adj i j then (x j)^2 else 0) =
      ∑ i, (G.degree i : ℝ)*(x i)^2 := by
    rw [sum_comm]
    simpa only [G.adj_comm] using hrow
  calc
    _ = ∑ i, ∑ j, ((if G.Adj i j then (x i)^2 else 0) +
        (if G.Adj i j then (x j)^2 else 0))/2 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = ((∑ i, ∑ j, if G.Adj i j then (x i)^2 else 0) +
        (∑ i, ∑ j, if G.Adj i j then (x j)^2 else 0))/2 := by
      simp only [← sum_div, sum_add_distrib]
    _ = _ := by rw [hrow, hcol]; ring

theorem adjacency_quadratic_abs_le_degrees (x : I → ℝ) :
    |quadraticValue (G.adjMatrix ℝ) x| ≤ ∑ i, (G.degree i : ℝ)*(x i)^2 := by
  rw [quadraticValue, G.dotProduct_mulVec_adjMatrix, ← sum_adj_squares G x]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro j _
  by_cases h : G.Adj i j
  · simp only [h, ite_true]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i+x j)],
      by nlinarith [sq_nonneg (x i-x j)]⟩
  · simp [h]

theorem adjacency_quadratic_abs_le {Δ : ℝ}
    (hdegree : ∀ i, (G.degree i : ℝ) ≤ Δ) (x : I → ℝ) :
    |quadraticValue (G.adjMatrix ℝ) x| ≤ Δ*(∑ i, (x i)^2) := by
  apply (adjacency_quadratic_abs_le_degrees G x).trans
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdegree i) (sq_nonneg _)

end SingleTuran.Endpoint
