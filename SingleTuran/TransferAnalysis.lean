/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Dynamics.FixedPoints.Topology
public import SingleSpectrum.CommonTactics

/-! # The scalar transfer map and interval extension

This file proves the real-analysis step in Section 8 of the draft.  The
combinatorial assertion that the map preserves the single-forbidden spectrum
is separate: here the input is an actual closed set invariant under the explicit
map, not an axiom asserting the desired interval conclusion.
-/

@[expose] public section

namespace SingleTuran

open Set Filter Function
open scoped Topology

/-- The transfer function at the fixed uniformity `r`. -/
noncomputable def upsilon (r : ℕ) (b : ℝ) : ℝ :=
  (((r : ℝ) - 1) / ((r : ℝ) - b)) ^ (r - 1)

theorem upsilon_one {r : ℕ} (hr : 2 ≤ r) : upsilon r 1 = 1 := by
  have h : (r : ℝ) - 1 ≠ 0 := by
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  simp [upsilon, h]

theorem hasDerivAt_upsilon {r : ℕ} (hr : 2 ≤ r) {b : ℝ}
    (hb : b < r) :
    HasDerivAt (upsilon r) ((((r : ℝ) - 1) / ((r : ℝ) - b)) ^ r) b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hd : ((2 + k : ℕ) : ℝ) - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb)
  have hbase := (hasDerivAt_const b (((2 + k : ℕ) : ℝ) - 1)).div
    ((hasDerivAt_const b (((2 + k : ℕ) : ℝ))).sub (hasDerivAt_id b)) hd
  have hp := hbase.pow ((2 + k) - 1)
  convert hp using 1
  · rfl
  · have hpow : 2 + k = k + 1 + 1 := by omega
    have hsub : 2 + k - 1 = k + 1 := by omega
    simp only [Pi.div_apply, Pi.sub_apply, id_eq, hsub,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_sub,
      mul_neg_one, neg_neg, Nat.add_sub_cancel]
    rw [hpow, pow_succ, pow_succ]
    have hd' : (2 : ℝ) + k - b ≠ 0 := by simpa using hd
    field_simp [hd']
    ring

theorem continuousAt_upsilon {r : ℕ} (hr : 2 ≤ r) {b : ℝ} (hb : b < r) :
    ContinuousAt (upsilon r) b := (hasDerivAt_upsilon hr hb).continuousAt

theorem continuousOn_upsilon {r : ℕ} (hr : 2 ≤ r) :
    ContinuousOn (upsilon r) (Icc 0 1) := by
  intro b hb
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact (continuousAt_upsilon hr (by linarith [hb.2])).continuousWithinAt

theorem upsilon_ratio_bounds {r : ℕ} (hr : 2 ≤ r) {b : ℝ} (hb : b < 1) :
    0 < ((r : ℝ) - 1) / ((r : ℝ) - b) ∧
      ((r : ℝ) - 1) / ((r : ℝ) - b) < 1 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : 0 < (r : ℝ) - b := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

theorem strictMonoOn_upsilon {r : ℕ} (hr : 2 ≤ r) :
    StrictMonoOn (upsilon r) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_upsilon hr) ?_
  intro b hb
  rw [interior_Icc] at hb
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rw [(hasDerivAt_upsilon hr (by linarith [hb.2])).deriv]
  exact pow_pos (upsilon_ratio_bounds hr hb.2).1 _

theorem upsilon_lt_one {r : ℕ} (hr : 2 ≤ r) {b : ℝ} (hb : b < 1) :
    upsilon r b < 1 :=
  pow_lt_one₀ (upsilon_ratio_bounds hr hb).1.le
    (upsilon_ratio_bounds hr hb).2 (by omega)

theorem lt_upsilon {r : ℕ} (hr : 2 ≤ r) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) : b < upsilon r b := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hanti : StrictAntiOn (fun x => upsilon r x - x) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_upsilon hr).sub continuousOn_id) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hdif : HasDerivAt (fun x => upsilon r x - x)
        ((((r : ℝ) - 1) / ((r : ℝ) - x)) ^ r - 1) x :=
      (hasDerivAt_upsilon hr (by linarith [hx.2])).sub (hasDerivAt_id x)
    rw [hdif.deriv]
    have hp := pow_lt_one₀ (upsilon_ratio_bounds hr hx.2).1.le
      (upsilon_ratio_bounds hr hx.2).2 (by omega : r ≠ 0)
    linarith
  have h := hanti ⟨hb0, hb1.le⟩ (by simp) hb1
  change upsilon r 1 - 1 < upsilon r b - b at h
  rw [upsilon_one hr] at h
  linarith

theorem upsilon_mapsTo_unitInterval {r : ℕ} (hr : 2 ≤ r) :
    MapsTo (upsilon r) (Icc 0 1) (Icc 0 1) := by
  intro b hb
  rcases hb.2.eq_or_lt with h | h
  · subst b
    simp [upsilon_one hr]
  · exact ⟨(hb.1.trans_lt (lt_upsilon hr hb.1 h)).le, (upsilon_lt_one hr h).le⟩

theorem le_upsilon {r : ℕ} (hr : 2 ≤ r) {b : ℝ} (hb : b ∈ Icc 0 1) :
    b ≤ upsilon r b := by
  rcases hb.2.eq_or_lt with h | h
  · subst b
    exact (upsilon_one hr).ge
  · exact (lt_upsilon hr hb.1 h).le

theorem upsilon_iterate_mem_unitInterval {r : ℕ} (hr : 2 ≤ r)
    {v : ℝ} (hv : v ∈ Icc 0 1) (n : ℕ) :
    (upsilon r)^[n] v ∈ Icc 0 1 :=
  (upsilon_mapsTo_unitInterval hr).iterate n hv

theorem monotone_upsilon_iterates {r : ℕ} (hr : 2 ≤ r)
    {v : ℝ} (hv : v ∈ Icc 0 1) :
    Monotone (fun n : ℕ => (upsilon r)^[n] v) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact le_upsilon hr (upsilon_iterate_mem_unitInterval hr hv n)

/-- At a fixed finite uniformity, the iterates of the explicit map converge to one. -/
theorem tendsto_upsilon_iterates {r : ℕ} (hr : 2 ≤ r)
    {v : ℝ} (hv : v ∈ Icc 0 1) :
    Tendsto (fun n : ℕ => (upsilon r)^[n] v) atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun n => (upsilon r)^[n] v
  have hmono : Monotone u := monotone_upsilon_iterates hr hv
  have hmem : ∀ n, u n ∈ Icc 0 1 := upsilon_iterate_mem_unitInterval hr hv
  have hbdd : BddAbove (range u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hmem n).2
  let l : ℝ := ⨆ n, u n
  have hlim : Tendsto u atTop (𝓝 l) := tendsto_atTop_ciSup hmono hbdd
  have hl : l ∈ Icc 0 1 := isClosed_Icc.mem_of_tendsto hlim
    (Eventually.of_forall hmem)
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hfixed : upsilon r l = l := isFixedPt_of_tendsto_iterate hlim
    (continuousAt_upsilon hr (by linarith [hl.2]))
  have hl1 : l = 1 := by
    apply le_antisymm hl.2
    by_contra hn
    have hlt := lt_upsilon hr hl.1 (lt_of_not_ge hn)
    rw [hfixed] at hlt
    exact lt_irrefl _ hlt
  simpa only [hl1] using hlim

/-- Preservation of a set of densities extends to its closure by continuity
on the unit interval. -/
theorem upsilon_mapsTo_closure {r : ℕ} (hr : 2 ≤ r)
    {S : Set ℝ} (hS : S ⊆ Icc 0 1) (hmap : MapsTo (upsilon r) S S) :
    MapsTo (upsilon r) (closure S) (closure S) :=
  hmap.closure_of_continuousOn
    ((continuousOn_upsilon hr).mono (closure_minimal hS isClosed_Icc))

/-- The final interval-extension argument from Section 8.  All hypotheses refer
to a concrete closed subset of the reals and the explicit same-uniformity map.
The overlap condition can be non-strict. -/
theorem interval_extension_of_upsilon {r : ℕ} (hr : 2 ≤ r)
    {C : Set ℝ} (hC : IsClosed C) {a v : ℝ}
    (ha : 0 ≤ a) (hav : a ≤ v) (hv : v ≤ 1)
    (hseed : Icc a v ⊆ C)
    (hmap : MapsTo (upsilon r) (C ∩ Icc 0 1) C)
    (hoverlap : upsilon r a ≤ v) :
    Icc a 1 ⊆ C := by
  let u : ℕ → ℝ := fun n => (upsilon r)^[n] v
  have hvI : v ∈ Icc 0 1 := ⟨ha.trans hav, hv⟩
  have hmem : ∀ n, u n ∈ Icc 0 1 := upsilon_iterate_mem_unitInterval hr hvI
  have hmono : Monotone u := monotone_upsilon_iterates hr hvI
  have hvu : ∀ n, v ≤ u n := fun n => by
    simpa only [u, Function.iterate_zero, id_eq] using hmono (Nat.zero_le n)
  have hau : ∀ n, a ≤ u n := fun n => hav.trans (hvu n)
  have hu : ∀ n, Icc a (u n) ⊆ C := by
    intro n
    induction n with
    | zero => simpa only [u, Function.iterate_zero, id_eq] using hseed
    | succ n ih =>
      intro x hx
      by_cases hxn : x ≤ u n
      · exact ih ⟨hx.1, hxn⟩
      · have hxu : u n < x := lt_of_not_ge hxn
        have hxleft : upsilon r a ≤ x := hoverlap.trans ((hvu n).trans hxu.le)
        have hxright : x ≤ upsilon r (u n) := by
          simpa only [u, Function.iterate_succ_apply'] using hx.2
        have hcont : ContinuousOn (upsilon r) (Icc a (u n)) :=
          (continuousOn_upsilon hr).mono (fun y hy =>
            ⟨ha.trans hy.1, hy.2.trans (hmem n).2⟩)
        obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (hau n) hcont ⟨hxleft, hxright⟩
        exact hmap ⟨ih hy, ha.trans hy.1, hy.2.trans (hmem n).2⟩
  have hlim : Tendsto u atTop (𝓝 1) := tendsto_upsilon_iterates hr hvI
  have hone : (1 : ℝ) ∈ C := hC.mem_of_tendsto hlim
    (Eventually.of_forall (fun n => hu n ⟨hau n, le_rfl⟩))
  intro x hx
  rcases hx.2.eq_or_lt with h | h
  · simpa only [h] using hone
  · have hevent : ∀ᶠ n in atTop, x < u n := (tendsto_order.1 hlim).1 x h
    obtain ⟨n, hn⟩ := hevent.exists
    exact hu n ⟨hx.1, hn.le⟩

/-- A version ready to apply to the actual set of single-forbidden densities. -/
theorem interval_extension_in_closure {r : ℕ} (hr : 2 ≤ r)
    {S : Set ℝ} (hS : S ⊆ Icc 0 1) (hmap : MapsTo (upsilon r) S S)
    {a v : ℝ} (ha : 0 ≤ a) (hav : a ≤ v) (hv : v ≤ 1)
    (hseed : Icc a v ⊆ closure S) (hoverlap : upsilon r a ≤ v) :
    Icc a 1 ⊆ closure S :=
  interval_extension_of_upsilon hr isClosed_closure ha hav hv hseed
    (fun _ hx => upsilon_mapsTo_closure hr hS hmap hx.1) hoverlap

end SingleTuran
