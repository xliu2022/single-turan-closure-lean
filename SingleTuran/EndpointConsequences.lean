/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointSeed
public import SingleTuran.InternalProof
public import SingleTuran.FamilyFromBC

/-! # Consequences after discharging the endpoint construction

The initial single-forbidden interval and the full family-spectrum
classification below are unconditional. Only the explicitly named final
single-forbidden conclusion still takes the ordinary transfer as input.
-/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum
open scoped Topology

theorem eventually_interval_past_barrier :
    ∀ᶠ r : ℕ in atTop, Icc (alpha r) (37/100:ℝ) ⊆ closedSingleTuranSpectrum r :=
  eventually_interval_past_barrier_of_endpoint_seed Endpoint.endpoint_seed

theorem eventually_familyTuranSpectrum_eq_gap :
    ∀ᶠ r : ℕ in atTop, familyTuranSpectrum r=({0}:Set ℝ) ∪ Icc (alpha r) 1 := by
  obtain ⟨d,hd,hprop,_⟩ := propagation_and_initial_interval_of_endpoint_seed Endpoint.endpoint_seed
  filter_upwards [eventually_ge_atTop d] with r hr
  exact familyTuranSpectrum_eq_gap_of_bc_intervals (by omega) (hprop r hr)

/-- The remaining mathematical input is displayed as an argument. This
is deliberately not named `main_theorem`, which is reserved for the
unconditional main theorem checked by the final acceptance gate. -/
theorem main_theorem_of_ordinary_transfer (htransfer : OrdinaryTransfer) : MainTheoremStatement :=
  main_theorem_of_seed_and_transfer Endpoint.endpoint_seed htransfer

end SingleTuran
