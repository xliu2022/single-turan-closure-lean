/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCFBounds
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Finite prefixes and the infinite continued-fraction limit

This formalizes the scalar convergence part of Li--Liu--Mubayi, Lemma 2.1.
The limit is the actual supremum of its finite zero-tail truncations. Its
uniform error follows from the proved finite-prefix contraction estimate.
No matrix or hypergraph endpoint identity is assumed here.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set Filter
open scoped Topology

def cfShift (ω : ℕ → Digit) (n : ℕ) : ℕ → Digit := fun j => ω (n + j)

@[simp] theorem cfShift_zero (ω : ℕ → Digit) : cfShift ω 0 = ω := by
  funext j
  simp [cfShift]

@[simp] theorem cfShift_add (ω : ℕ → Digit) (n m : ℕ) :
    cfShift (cfShift ω n) m = cfShift ω (n + m) := by
  funext j
  simp only [cfShift, Nat.add_assoc]

noncomputable def cfPrefix (ω : ℕ → Digit) (s : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => t
  | n + 1 => fun t => cfStep (ω 0) s (cfPrefix (cfShift ω 1) s n t)

noncomputable def cfTruncation (ω : ℕ → Digit) (s : ℝ) (n : ℕ) : ℝ :=
  cfPrefix ω s n 0

theorem zero_mem_tailInterval : (0 : ℝ) ∈ tailInterval := by
  norm_num [tailInterval]

theorem cfPrefix_mapsTo (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) (n : ℕ) :
    MapsTo (cfPrefix ω s n) tailInterval tailInterval := by
  induction n generalizing ω with
  | zero => exact fun _ ht => ht
  | succ n ih =>
    intro t ht
    exact cfStep_mapsTo hs (ω 0) (ih (cfShift ω 1) ht)

theorem cfPrefix_monotone (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) (n : ℕ) :
    MonotoneOn (cfPrefix ω s n) tailInterval := by
  induction n generalizing ω with
  | zero => exact fun _ _ _ _ htu => htu
  | succ n ih =>
    intro t ht u hu htu
    exact cfStep_monotone hs (ω 0)
      (cfPrefix_mapsTo _ hs n ht) (cfPrefix_mapsTo _ hs n hu)
      (ih (cfShift ω 1) ht hu htu)

theorem cfPrefix_lipschitz (ω : ℕ → Digit) {s t u : ℝ}
    (hs : s ∈ parameterInterval) (ht : t ∈ tailInterval) (hu : u ∈ tailInterval) (n : ℕ) :
    |cfPrefix ω s n t - cfPrefix ω s n u| ≤ (9 / 16 : ℝ) ^ n * |t - u| := by
  induction n generalizing ω with
  | zero => simp [cfPrefix]
  | succ n ih =>
    have h := cfStep_lipschitz hs (cfPrefix_mapsTo (cfShift ω 1) hs n ht)
      (cfPrefix_mapsTo (cfShift ω 1) hs n hu) (ω 0)
    have h' := mul_le_mul_of_nonneg_left (ih (cfShift ω 1)) (by norm_num : (0 : ℝ) ≤ 9 / 16)
    calc
      |cfPrefix ω s (n + 1) t - cfPrefix ω s (n + 1) u| ≤
          (9 / 16 : ℝ) * |cfPrefix (cfShift ω 1) s n t - cfPrefix (cfShift ω 1) s n u| := h
      _ ≤ (9 / 16 : ℝ) * ((9 / 16 : ℝ) ^ n * |t - u|) := h'
      _ = (9 / 16 : ℝ) ^ (n + 1) * |t - u| := by rw [pow_succ]; ring

theorem cfPrefix_add (ω : ℕ → Digit) (s : ℝ) (n m : ℕ) (t : ℝ) :
    cfPrefix ω s (n + m) t = cfPrefix ω s n (cfPrefix (cfShift ω n) s m t) := by
  induction n generalizing ω with
  | zero => simp [cfPrefix]
  | succ n ih =>
    rw [Nat.succ_add]
    change cfStep (ω 0) s (cfPrefix (cfShift ω 1) s (n + m) t) =
      cfStep (ω 0) s (cfPrefix (cfShift ω 1) s n (cfPrefix (cfShift ω (n + 1)) s m t))
    rw [ih, cfShift_add]
    simp only [Nat.one_add]

theorem cfTruncation_mem_tailInterval (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (n : ℕ) : cfTruncation ω s n ∈ tailInterval :=
  cfPrefix_mapsTo ω hs n zero_mem_tailInterval

theorem monotone_cfTruncation (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) :
    Monotone (cfTruncation ω s) := by
  apply monotone_nat_of_le_succ
  intro n
  change cfPrefix ω s n 0 ≤ cfPrefix ω s (n + 1) 0
  rw [cfPrefix_add ω s n 1 0]
  have ht := cfPrefix_mapsTo (cfShift ω n) hs 1 zero_mem_tailInterval
  exact cfPrefix_monotone ω hs n zero_mem_tailInterval ht ht.1

theorem cfPrefix_mono_digits {ω η : ℕ → Digit} (hωη : ∀ j, ω j ≤ η j)
    {s t : ℝ} (hs : s ∈ parameterInterval) (ht : t ∈ tailInterval) (n : ℕ) :
    cfPrefix ω s n t ≤ cfPrefix η s n t := by
  induction n generalizing ω η with
  | zero => exact le_rfl
  | succ n ih =>
    apply le_trans (cfStep_monotone hs (ω 0)
      (cfPrefix_mapsTo _ hs n ht) (cfPrefix_mapsTo _ hs n ht)
      (ih (fun j => hωη (1 + j))))
    exact cfStep_monotone_digit hs (cfPrefix_mapsTo _ hs n ht) (hωη 0)

theorem cfTruncation_bddAbove (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) :
    BddAbove (range (cfTruncation ω s)) := by
  refine ⟨3 / 4, ?_⟩
  rintro x ⟨n, rfl⟩
  exact (cfTruncation_mem_tailInterval ω hs n).2

/-- The continued fraction is defined by its actual finite truncations. -/
noncomputable def xi (ω : ℕ → Digit) (s : ℝ) : ℝ := ⨆ n : ℕ, cfTruncation ω s n

theorem cfTruncation_le_xi (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) (n : ℕ) :
    cfTruncation ω s n ≤ xi ω s := le_ciSup (cfTruncation_bddAbove ω hs) n

theorem xi_mem_tailInterval (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) :
    xi ω s ∈ tailInterval := by
  constructor
  · have h := cfTruncation_le_xi ω hs 0
    simpa only [cfTruncation, cfPrefix] using h
  · exact ciSup_le (fun n => (cfTruncation_mem_tailInterval ω hs n).2)

theorem tendsto_cfTruncation (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) :
    Tendsto (cfTruncation ω s) atTop (𝓝 (xi ω s)) :=
  tendsto_atTop_ciSup (monotone_cfTruncation ω hs) (cfTruncation_bddAbove ω hs)

theorem cfTruncation_tail_bound (ω : ℕ → Digit) {s : ℝ}
    (hs : s ∈ parameterInterval) (n m : ℕ) :
    cfTruncation ω s (n + m) - cfTruncation ω s n ≤ (3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n := by
  have ht := cfPrefix_mapsTo (cfShift ω n) hs m zero_mem_tailInterval
  have h := cfPrefix_lipschitz ω hs ht zero_mem_tailInterval n
  have habs : |cfPrefix (cfShift ω n) s m 0 - 0| ≤ (3 / 4 : ℝ) := by
    rw [sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  have hmul := mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ (9 / 16 : ℝ) ^ n)
  have hbound := (le_abs_self _).trans (h.trans hmul)
  unfold cfTruncation
  rw [cfPrefix_add]
  simpa only [mul_comm] using hbound

/-- The exact uniform error estimate from Lemma 2.1(4). -/
theorem cfTruncation_error (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) (n : ℕ) :
    0 ≤ xi ω s - cfTruncation ω s n ∧
      xi ω s - cfTruncation ω s n ≤ (3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n := by
  refine ⟨sub_nonneg.mpr (cfTruncation_le_xi ω hs n), ?_⟩
  apply (sub_le_iff_le_add).mpr
  apply ciSup_le
  intro m
  rcases le_total n m with hnm | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have h := cfTruncation_tail_bound ω hs n k
    linarith
  · have h := monotone_cfTruncation ω hs hmn
    have he : (0 : ℝ) ≤ (3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n := by positivity
    linarith

theorem xi_monotone_digits {ω η : ℕ → Digit} (hωη : ∀ j, ω j ≤ η j)
    {s : ℝ} (hs : s ∈ parameterInterval) : xi ω s ≤ xi η s :=
  ciSup_mono (cfTruncation_bddAbove η hs)
    (fun n => cfPrefix_mono_digits hωη hs zero_mem_tailInterval n)

end SingleTuran.Endpoint
