/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.Basic
public import Mathlib.Analysis.SpecialFunctions.Choose

/-! # Equivalence of the binomial and homogeneous density normalizations -/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace SingleSpectrum.RGraph

theorem tendsto_factorial_choose_div_pow (r : ℕ) :
    Tendsto (fun n : ℕ => (r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 1) := by
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ r ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
  have h := (isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial r)
  change Tendsto (fun n : ℕ => (n.descFactorial r : ℝ) / (n : ℝ) ^ r) atTop (𝓝 1) at h
  simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] using h

theorem extremalDensity_mul_normalization {r : ℕ} {W : Type*} [DecidableEq W]
    (F : RGraph r W) (n : ℕ) :
    extremalDensity F n * ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) =
      (r.factorial : ℝ) * (extremalNumber F n : ℝ) / (n : ℝ) ^ r := by
  by_cases hc : n.choose r = 0
  · have he : extremalNumber F n = 0 := by
      have h := extremalNumber_le_choose F n
      omega
    simp [extremalDensity, hc, he]
  · have hc' : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast hc
    unfold extremalDensity
    calc
      (extremalNumber F n : ℝ) / (n.choose r : ℝ) *
          ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) =
        ((extremalNumber F n : ℝ) / (n.choose r : ℝ) * (n.choose r : ℝ)) *
          ((r.factorial : ℝ) / (n : ℝ) ^ r) := by ring
      _ = (extremalNumber F n : ℝ) * ((r.factorial : ℝ) / (n : ℝ) ^ r) := by
        rw [div_mul_cancel₀ _ hc']
      _ = _ := by ring

/-- The normalized edge polynomial of an extremal graph at uniform weights
has the same limit as its ordinary edge density. -/
theorem tendsto_factorial_extremalNumber_div_pow {r : ℕ} {W : Type*} [DecidableEq W]
    {F : RGraph r W} (hF : F.edges.Nonempty) :
    Tendsto (fun n : ℕ => (r.factorial : ℝ) * (extremalNumber F n : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 (turanDensity F)) := by
  have h := (tendsto_turanDensity hF).mul (tendsto_factorial_choose_div_pow r)
  simpa only [extremalDensity_mul_normalization, mul_one] using h

end SingleSpectrum.RGraph
