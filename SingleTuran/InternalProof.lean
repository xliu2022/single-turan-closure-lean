/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.SeedWidening
public import SingleTuran.BCPropagation
public import SingleTuran.InitialInterval
public import SingleTuran.ProfileIntervals
public import SingleTuran.FinalTransfer

/-! # Assembly of the manuscript, with its two external inputs exposed

This file connects the actual finite constructions to the ordinary Turán
spectrum. The endpoint seed and ordinary-density transfer are explicit
propositions supplied as arguments. Neither is asserted here, and this file
does not declare an unconditional `main_theorem`.
-/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum
open scoped Topology

theorem propagation_and_initial_interval_of_endpoint_seed (hseed : EndpointSeed) :
    ∃ d₀ : ℕ, 3 ≤ d₀ ∧
      (∀ d : ℕ, d₀ ≤ d → ∀ b : ℝ, b < 1 → HasBCInterval d (alpha d) b) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop,
        Icc (alpha r) δ ⊆ closedSingleTuranSpectrum r) := by
  obtain ⟨d₁, _, hwide⟩ := wide_seed_of_endpoint_seed hseed
  let d₀ := max d₁ 3
  have hd₀ : 3 ≤ d₀ := le_max_right _ _
  have hwide' : ∀ d : ℕ, d₀ ≤ d → HasBCInterval d (alpha d) (3 * alpha d) := by
    intro d hd
    exact hwide d ((le_max_left _ _).trans hd)
  refine ⟨d₀, hd₀, ?_, ?_⟩
  · intro d hd b hb
    exact wide_bc_interval_propagates (hd₀.trans hd) (hwide' d hd) hb
  · obtain ⟨L, D, hclass⟩ := hwide' d₀ le_rfl
    exact exists_initial_interval_of_fixed_bc_interval d₀ L D hd₀ hclass

theorem eventually_interval_past_barrier_of_endpoint_seed (hseed : EndpointSeed) :
    ∀ᶠ r : ℕ in atTop,
      Icc (alpha r) (37 / 100 : ℝ) ⊆ closedSingleTuranSpectrum r := by
  obtain ⟨d₀, hd₀, hprop, hinit⟩ := propagation_and_initial_interval_of_endpoint_seed hseed
  exact eventually_interval_past_barrier_of_propagation hd₀ hprop hinit

/-- The exact main conclusion, conditional only on the two explicitly
named external results. This theorem is not the unconditional main theorem. -/
theorem main_theorem_of_seed_and_transfer
    (hseed : EndpointSeed) (htransfer : OrdinaryTransfer) : MainTheoremStatement :=
  main_of_pastbarrier_and_transfer
    (eventually_interval_past_barrier_of_endpoint_seed hseed) htransfer

end SingleTuran
