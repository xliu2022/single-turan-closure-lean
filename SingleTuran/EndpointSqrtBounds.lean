/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointRealization
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin

/-! # A finite square-root estimate for the optimizer

The endpoint source only requires the sum of square roots to be below one.
We use the simpler bound `105/128`: all fourteen leaf slots are bounded by
their spine weight, and `sqrt(3/4) < 7/8` gives a finite geometric sum.
This replaces the stronger numerical bound in the source with a sufficient
one and retains the exact constants `L = 2^16` and `β/ν ≤ 4/L`.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

theorem geometric_seven_eighths_sum (m : ℕ) :
    (∑ i : Fin m, (7/8 : ℝ)^(i.val+1)) = 7*(1-(7/8 : ℝ)^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin m, (7/8 : ℝ)^(i.val+1)) + (7/8 : ℝ)^(m+1) = _
    rw [ih, pow_succ]
    ring

theorem geometric_seven_eighths_sum_le (m : ℕ) :
    (∑ i : Fin m, (7/8 : ℝ)^(i.val+1)) ≤ 7 := by
  rw [geometric_seven_eighths_sum]
  have h : 0 ≤ (7/8 : ℝ)^m := by positivity
  linarith

theorem sqrt_geometric_bound {x : ℝ} (n : ℕ)
    (hx : x ≤ (1/16384 : ℝ)*(3/4 : ℝ)^n) :
    Real.sqrt x ≤ (7/8 : ℝ)^n/128 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hpow : (3/4 : ℝ)^n ≤ ((7/8 : ℝ)^n)^2 := by
    calc
      _ ≤ ((7/8 : ℝ)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  nlinarith only [hx, hpow]

/-- The actual finite index set includes all padded leaf slots and reserves. -/
theorem padded_sqrt_sum_le {m : ℕ}
    (u : (Fin m ⊕ (Fin m × Fin 14)) ⊕ Fin 4 → ℝ)
    (hspine : ∀ i : Fin m, u (Sum.inl (Sum.inl i)) ≤
      (1/16384 : ℝ)*(3/4 : ℝ)^(i.val+1))
    (hleaf : ∀ i : Fin m, ∀ k : Fin 14,
      u (Sum.inl (Sum.inr (i,k))) ≤ u (Sum.inl (Sum.inl i)))
    (hreserve : ∀ k : Fin 4, u (Sum.inr k)=0) :
    (∑ v, Real.sqrt (u v)) ≤ (105/128 : ℝ) := by
  have hspineSum : (∑ i : Fin m, Real.sqrt (u (Sum.inl (Sum.inl i)))) ≤ (7/128 : ℝ) := by
    calc
      _ ≤ ∑ i : Fin m, (7/8 : ℝ)^(i.val+1)/128 :=
        sum_le_sum fun i _ => sqrt_geometric_bound _ (hspine i)
      _ = (∑ i : Fin m, (7/8 : ℝ)^(i.val+1))/128 := by rw [sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (geometric_seven_eighths_sum_le m) (by norm_num)
  have hleafSum : (∑ i : Fin m, ∑ k : Fin 14, Real.sqrt (u (Sum.inl (Sum.inr (i,k))))) ≤
      14*(∑ i : Fin m, Real.sqrt (u (Sum.inl (Sum.inl i)))) := by
    calc
      _ ≤ ∑ i : Fin m, ∑ _k : Fin 14, Real.sqrt (u (Sum.inl (Sum.inl i))) := by
        apply sum_le_sum
        intro i _
        exact sum_le_sum fun k _ => Real.sqrt_le_sqrt (hleaf i k)
      _ = _ := by simp [mul_sum]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, hreserve,
    Real.sqrt_zero, sum_const_zero, add_zero]
  linarith

theorem padded_sqrt_sum_lt_one {m : ℕ}
    (u : (Fin m ⊕ (Fin m × Fin 14)) ⊕ Fin 4 → ℝ)
    (hspine : ∀ i : Fin m, u (Sum.inl (Sum.inl i)) ≤
      (1/16384 : ℝ)*(3/4 : ℝ)^(i.val+1))
    (hleaf : ∀ i : Fin m, ∀ k : Fin 14,
      u (Sum.inl (Sum.inr (i,k))) ≤ u (Sum.inl (Sum.inl i)))
    (hreserve : ∀ k : Fin 4, u (Sum.inr k)=0) :
    (∑ v, Real.sqrt (u v)) < 1 :=
  (padded_sqrt_sum_le u hspine hleaf hreserve).trans_lt (by norm_num)

end SingleTuran.Endpoint
