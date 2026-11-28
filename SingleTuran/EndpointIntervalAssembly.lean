/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Asymptotic overlap and assembly at the endpoint

An explicit error of order `n⁻⁵` preserves the strict gap between two
leading coefficients of order `n⁻⁴`. Consecutive intervals consequently
overlap, and their union, together with its limiting endpoint, contains an
interval. These are the scalar final steps of Li--Liu--Mubayi, Theorem 1.2.
The statements concern the actual endpoint sequences and actual set supplied
to them; no assertion about the hypergraph construction is assumed here.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set Filter
open scoped Topology

/-- Multiplying the explicit fifth-order error by `n⁴` leaves an error
bounded by `C/n`, so the normalized endpoint has its claimed leading limit. -/
theorem tendsto_normalized_endpoint_of_error_bound {f : ℕ → ℝ} {a C : ℝ}
    (herr : ∀ᶠ n : ℕ in atTop,
      |f n - (1 + a / (n : ℝ) ^ 4)| ≤ C / (n : ℝ) ^ 5) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (f n - 1)) atTop (𝓝 a) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ 4 * (f n - 1) - a| ≤ C / (n : ℝ) := by
    filter_upwards [herr, eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hid : (n : ℝ) ^ 4 * (f n - 1) - a =
        (n : ℝ) ^ 4 * (f n - (1 + a / (n : ℝ) ^ 4)) := by
      field_simp
      ring
    rw [hid, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)]
    calc
      (n : ℝ) ^ 4 * |f n - (1 + a / (n : ℝ) ^ 4)| ≤
          (n : ℝ) ^ 4 * (C / (n : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = C / (n : ℝ) := by field_simp
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hbound
    (tendsto_const_div_atTop_nhds_zero_nat C)

/-- A finite fourth-order normalized limit gives the unscaled endpoint limit. -/
theorem tendsto_endpoint_of_normalized_limit {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (f n - 1)) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 1) := by
  have hzero : Tendsto
      (fun n : ℕ => ((n : ℝ) ^ 4 * (f n - 1)) * (1 / (n : ℝ)) ^ 4)
      atTop (𝓝 0) := by
    simpa using h.mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 4)
  have heq : (fun n : ℕ => ((n : ℝ) ^ 4 * (f n - 1)) * (1 / (n : ℝ)) ^ 4)
      =ᶠ[atTop] (fun n : ℕ => f n - 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hadd := (hzero.congr' heq).add_const 1
  simpa only [sub_add_cancel, zero_add] using hadd

/-- Shifting the sequence by one does not change its normalized leading term. -/
theorem tendsto_shift_normalized_endpoint {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (f n - 1)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (f (n + 1) - 1)) atTop (𝓝 a) := by
  have hshift : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 4 * (f (n + 1) - 1))
      atTop (𝓝 a) := (tendsto_add_atTop_iff_nat 1).mpr h
  have hratio := (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 4
  have hmul := hratio.mul hshift
  have heq : (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ 4 *
        (((n + 1 : ℕ) : ℝ) ^ 4 * (f (n + 1) - 1))) =
      (fun n : ℕ => (n : ℝ) ^ 4 * (f (n + 1) - 1)) := by
    funext n
    have hnne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, div_pow]
    field_simp
  simpa only [one_pow, one_mul, heq] using hmul

/-- A strict positive gap between leading coefficients gives both directions
of consecutive overlap, as well as correctly ordered endpoints above one. -/
theorem eventually_endpoint_intervals_overlap {lo hi : ℕ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hlo : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (lo n - 1)) atTop (𝓝 a))
    (hhi : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (hi n - 1)) atTop (𝓝 b)) :
    ∀ᶠ n : ℕ in atTop,
      1 < lo n ∧ lo n < hi n ∧ lo n < hi (n + 1) ∧ lo (n + 1) < hi n := by
  have hgap : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (hi n - lo n))
      atTop (𝓝 (b - a)) := by
    convert hhi.sub hlo using 1
    funext n
    ring
  have hcross : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (hi (n + 1) - lo n))
      atTop (𝓝 (b - a)) := by
    convert (tendsto_shift_normalized_endpoint hhi).sub hlo using 1
    funext n
    ring
  have hcross' : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (hi n - lo (n + 1)))
      atTop (𝓝 (b - a)) := by
    convert hhi.sub (tendsto_shift_normalized_endpoint hlo) using 1
    funext n
    ring
  filter_upwards [hlo.eventually_const_lt ha,
    hgap.eventually_const_lt (sub_pos.mpr hab),
    hcross.eventually_const_lt (sub_pos.mpr hab),
    hcross'.eventually_const_lt (sub_pos.mpr hab), eventually_ge_atTop 1]
    with n hn hgapn hcrossn hcrossn' hn1
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 4 := by
    apply pow_pos
    exact_mod_cast (show 0 < n by omega)
  exact ⟨sub_pos.mp ((mul_pos_iff_of_pos_left hnpos).mp hn),
    sub_pos.mp ((mul_pos_iff_of_pos_left hnpos).mp hgapn),
    sub_pos.mp ((mul_pos_iff_of_pos_left hnpos).mp hcrossn),
    sub_pos.mp ((mul_pos_iff_of_pos_left hnpos).mp hcrossn')⟩

/-- Select the first interval whose lower endpoint has passed a given point.
Consecutive overlap puts that point below the selected upper endpoint. -/
theorem exists_mem_endpoint_interval {lo hi : ℕ → ℝ} {N : ℕ}
    (hlim : Tendsto lo atTop (𝓝 1))
    (hoverlap : ∀ n, N ≤ n → lo n ≤ hi (n + 1))
    {x : ℝ} (hx : 1 < x) (hxhi : x ≤ hi N) :
    ∃ n, N ≤ n ∧ x ∈ Icc (lo n) (hi n) := by
  have hex : ∃ k : ℕ, lo (N + k) ≤ x := by
    obtain ⟨n, hn, hNn⟩ :=
      ((hlim.eventually (Iio_mem_nhds hx)).and (eventually_ge_atTop N)).exists
    exact ⟨n - N, by simpa only [Nat.add_sub_of_le hNn] using hn.le⟩
  let k := Nat.find hex
  have hk : lo (N + k) ≤ x := Nat.find_spec hex
  refine ⟨N + k, by omega, hk, ?_⟩
  by_cases hk0 : k = 0
  · simpa only [hk0, Nat.add_zero] using hxhi
  · have hprev : x < lo (N + (k - 1)) := by
      apply lt_of_not_ge
      exact Nat.find_min hex (show k - 1 < k by omega)
    have hnext := hoverlap (N + (k - 1)) (by omega)
    have hind : N + (k - 1) + 1 = N + k := by omega
    exact hprev.le.trans (hind ▸ hnext)

/-- The overlapping intervals and their limit point contain an actual
endpoint interval. No closedness hypothesis on `S` is needed. -/
theorem endpoint_interval_of_normalized_limits {S : Set ℝ} {lo hi : ℕ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hlo : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (lo n - 1)) atTop (𝓝 a))
    (hhi : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (hi n - 1)) atTop (𝓝 b))
    (hone : 1 ∈ S) (hinterval : ∀ᶠ n : ℕ in atTop, Icc (lo n) (hi n) ⊆ S) :
    ∃ ε > 0, Icc 1 (1 + ε) ⊆ S := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_endpoint_intervals_overlap ha hab hlo hhi).and hinterval)
  have hN0 := hN N le_rfl
  refine ⟨hi N - 1, sub_pos.mpr (hN0.1.1.trans hN0.1.2.1), ?_⟩
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hxeq | hxgt
  · simpa only [← hxeq] using hone
  · obtain ⟨n, hn, hxn⟩ := exists_mem_endpoint_interval
      (tendsto_endpoint_of_normalized_limit hlo)
      (fun n hn => (hN n hn).1.2.2.1.le) hxgt (by linarith [hx.2])
    exact (hN n hn).2 hxn

/-- The explicit fourth-order terms and fifth-order error bounds in
Proposition 2.5 suffice for the final endpoint assembly. -/
theorem endpoint_interval_of_error_bounds {S : Set ℝ} {lo hi : ℕ → ℝ}
    {a b C : ℝ} (ha : 0 < a) (hab : a < b)
    (hlo : ∀ᶠ n : ℕ in atTop,
      |lo n - (1 + a / (n : ℝ) ^ 4)| ≤ C / (n : ℝ) ^ 5)
    (hhi : ∀ᶠ n : ℕ in atTop,
      |hi n - (1 + b / (n : ℝ) ^ 4)| ≤ C / (n : ℝ) ^ 5)
    (hone : 1 ∈ S) (hinterval : ∀ᶠ n : ℕ in atTop, Icc (lo n) (hi n) ⊆ S) :
    ∃ ε > 0, Icc 1 (1 + ε) ⊆ S :=
  endpoint_interval_of_normalized_limits ha hab
    (tendsto_normalized_endpoint_of_error_bound hlo)
    (tendsto_normalized_endpoint_of_error_bound hhi) hone hinterval

end SingleTuran.Endpoint
