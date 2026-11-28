/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointScalar
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Scalar product caps for disjoint four-sets -/

@[expose] public section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

theorem four_product_le_quarter_power {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * c * d ≤ ((a + b + c + d) / 4) ^ 4 := by
  have hab : a * b ≤ (a + b) ^ 2 / 4 := by nlinarith [sq_nonneg (a - b)]
  have hcd : c * d ≤ (c + d) ^ 2 / 4 := by nlinarith [sq_nonneg (c - d)]
  have hgroup : (a + b) * (c + d) ≤ (a + b + c + d) ^ 2 / 4 := by
    nlinarith [sq_nonneg (a + b - c - d)]
  have hgroup0 : 0 ≤ (a + b) * (c + d) := by positivity
  have hsq := (sq_le_sq₀ hgroup0 (by positivity)).mpr hgroup
  have hprod := mul_le_mul hab hcd (mul_nonneg hc hd)
    (by positivity : 0 ≤ (a + b) ^ 2 / 4)
  nlinarith

theorem sum_fourth_le_fourth_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, f i ^ 4) ≤ (∑ i ∈ s, f i) ^ 4 := by
  have hsquare := sum_sq_le_sq_sum_of_nonneg hf
  have hfourth := sum_sq_le_sq_sum_of_nonneg
    (s := s) (f := fun i => f i ^ 2) (fun i _ => sq_nonneg (f i))
  have hmono := (sq_le_sq₀ (sum_nonneg (fun i _ => sq_nonneg (f i)))
    (sq_nonneg (∑ i ∈ s, f i))).mpr hsquare
  have hpow (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  simpa only [hpow] using hfourth.trans hmono

end SingleTuran.Endpoint
