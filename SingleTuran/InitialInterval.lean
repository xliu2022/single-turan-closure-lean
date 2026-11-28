/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.InitialAnchorClosure
public import SingleTuran.AnchorIntervalAnalysis

/-! # A fixed positive initial interval

The seed interval is an explicit hypothesis about the closure of actual
bounded-collision template values. The endpoint below uses the convenient
finite estimate `δ = 3 * (1/3)^d`, which suffices for the manuscript's
existence assertion and avoids any asymptotic endpoint estimate.
-/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum
open scoped Topology

theorem initial_interval_at_uniformity_of_fixed_bc_interval
    (d r L D : ℕ) (hd : 3 ≤ d) (hdr : d < r)
    (hr : collisionBound d L D ≤ r)
    (hclass : Set.Icc (alpha d) (3 * alpha d) ⊆ bcClosure d L D) :
    Set.Icc (alpha r) (3 * (1 / 3 : ℝ) ^ d) ⊆ closedSingleTuranSpectrum r := by
  apply initial_interval_of_anchor_intervals hdr
  intro t ht htr
  let j := r - d - t
  have heq : d + t + j = r := by dsimp [j]; omega
  have h := initial_anchor_interval_of_bcClosure d t j hd (by omega) L D
    (by rw [heq]; exact hr) hclass
  simpa only [heq] using h

/-- Lemma 5.5: one fixed uniformity with a threefold BC interval gives a
positive initial interval in every sufficiently large uniformity. -/
theorem exists_initial_interval_of_fixed_bc_interval
    (d L D : ℕ) (hd : 3 ≤ d)
    (hclass : Set.Icc (alpha d) (3 * alpha d) ⊆ bcClosure d L D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop,
      Set.Icc (alpha r) δ ⊆ closedSingleTuranSpectrum r := by
  refine ⟨3 * (1 / 3 : ℝ) ^ d, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (collisionBound d L D) (d + 1))] with r hr
  exact initial_interval_at_uniformity_of_fixed_bc_interval d r L D hd
    (by have hh := (le_max_right (collisionBound d L D) (d + 1)).trans hr; omega)
    ((le_max_left (collisionBound d L D) (d + 1)).trans hr) hclass

end SingleTuran
