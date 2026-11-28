/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCF
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order

/-! # Joint continuity and prefix identities for the continued fraction

The finite prefixes are continuous in the product topology on digit
sequences and in the real parameter. Their proved uniform error estimate
gives joint continuity of the actual infinite continued-fraction limit.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set Filter
open scoped Topology

abbrev CFParameter := {s : ℝ // s ∈ parameterInterval}
abbrev CFTail := {t : ℝ // t ∈ tailInterval}
abbrev CFDomain := (ℕ → Digit) × CFParameter

theorem continuous_cfShift (n : ℕ) : Continuous (fun ω : ℕ → Digit => cfShift ω n) := by
  exact continuous_pi (fun j => continuous_apply (n + j))

theorem continuous_cfStep_domain :
    Continuous (fun p : Digit × (CFParameter × CFTail) => cfStep p.1 p.2.1 p.2.2) := by
  have hd : Continuous (fun p : Digit × (CFParameter × CFTail) => digitValue p.1) :=
    (continuous_of_discreteTopology : Continuous digitValue).comp continuous_fst
  have hs : Continuous (fun p : Digit × (CFParameter × CFTail) => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have ht : Continuous (fun p : Digit × (CFParameter × CFTail) => (p.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hs0 : ∀ p : Digit × (CFParameter × CFTail), (p.2.1 : ℝ) ≠ 0 :=
    fun p => (parameter_pos p.2.1.property).ne'
  have hden0 : ∀ p : Digit × (CFParameter × CFTail),
      cfDiagonal p.1 p.2.1 - (p.2.2 : ℝ) ≠ 0 := by
    intro p
    have h := cfDenominator_gt p.2.1.property p.2.2.property p.1
    exact ne_of_gt (by linarith)
  exact continuous_const.div ((hs.sub (hd.div hs hs0)).sub ht) hden0

theorem continuous_cfPrefix (n : ℕ) {t : ℝ} (ht : t ∈ tailInterval) :
    Continuous (fun p : CFDomain => cfPrefix p.1 p.2 n t) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hshift : Continuous (fun p : CFDomain => (cfShift p.1 1, p.2)) :=
      ((continuous_cfShift 1).comp continuous_fst).prodMk continuous_snd
    have hinner : Continuous (fun p : CFDomain => cfPrefix (cfShift p.1 1) p.2 n t) :=
      ih.comp hshift
    have htail : Continuous (fun p : CFDomain =>
        (⟨cfPrefix (cfShift p.1 1) p.2 n t,
          cfPrefix_mapsTo _ p.2.property n ht⟩ : CFTail)) := hinner.subtype_mk _
    have hhead : Continuous (fun p : CFDomain => p.1 0) :=
      (continuous_apply 0).comp continuous_fst
    have h := continuous_cfStep_domain.comp (hhead.prodMk (continuous_snd.prodMk htail))
    simpa only [Function.comp_def, cfPrefix] using h

theorem continuous_cfTruncation (n : ℕ) :
    Continuous (fun p : CFDomain => cfTruncation p.1 p.2 n) :=
  continuous_cfPrefix n zero_mem_tailInterval

/-- The convergence is uniform simultaneously in the sequence and parameter. -/
theorem tendstoUniformly_cfTruncation :
    TendstoUniformly (fun n : ℕ => fun p : CFDomain => cfTruncation p.1 p.2 n)
      (fun p : CFDomain => xi p.1 p.2) atTop := by
  have hq : Tendsto (fun n : ℕ => (3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num : (9 / 16 : ℝ) < 1)).const_mul (3 / 4 : ℝ)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hq.eventually (Iio_mem_nhds hε)] with n hn
  intro p
  have h := cfTruncation_error p.1 p.2.property n
  rw [Real.dist_eq, abs_of_nonneg h.1]
  exact h.2.trans_lt hn

theorem continuous_xi : Continuous (fun p : CFDomain => xi p.1 p.2) :=
  tendstoUniformly_cfTruncation.continuous
    (Eventually.of_forall continuous_cfTruncation).frequently

theorem continuousAt_cfStep_tail {s t : ℝ} (hs : s ∈ parameterInterval)
    (ht : t ∈ tailInterval) (d : Digit) : ContinuousAt (cfStep d s) t := by
  have hden0 : cfDiagonal d s - t ≠ 0 :=
    ne_of_gt (by linarith [cfDenominator_gt hs ht d])
  unfold cfStep
  fun_prop

/-- Removing the first digit gives the exact functional identity. -/
theorem xi_eq_cfStep (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) :
    xi ω s = cfStep (ω 0) s (xi (cfShift ω 1) s) := by
  have hlim := (continuousAt_cfStep_tail hs (xi_mem_tailInterval (cfShift ω 1) hs) (ω 0)).tendsto.comp
    (tendsto_cfTruncation (cfShift ω 1) hs)
  have hlim' : Tendsto (fun n : ℕ => cfTruncation ω s (n + 1)) atTop (𝓝 (xi ω s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_cfTruncation ω hs)
  exact tendsto_nhds_unique hlim' (by
    simpa only [cfTruncation, cfPrefix, Function.comp_def] using hlim)

theorem xi_mem_open_tailInterval (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) :
    xi ω s ∈ Ioo 0 (3 / 4 : ℝ) := by
  rw [xi_eq_cfStep ω hs]
  exact cfStep_mem_open hs (xi_mem_tailInterval (cfShift ω 1) hs) (ω 0)

theorem xi_eq_prefix (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) (n : ℕ) :
    xi ω s = cfPrefix ω s n (xi (cfShift ω n) s) := by
  induction n generalizing ω with
  | zero => simp [cfPrefix]
  | succ n ih =>
    rw [xi_eq_cfStep ω hs]
    change cfStep (ω 0) s (xi (cfShift ω 1) s) =
      cfStep (ω 0) s (cfPrefix (cfShift ω 1) s n (xi (cfShift ω (n + 1)) s))
    rw [ih, cfShift_add]
    simp only [Nat.one_add]

theorem xi_constant_fixedpoint (d : Digit) {s : ℝ} (hs : s ∈ parameterInterval) :
    xi (fun _ => d) s = cfStep d s (xi (fun _ => d) s) := by
  have hshift : cfShift (fun _ => d) 1 = (fun _ => d) := by funext j; rfl
  simpa only [hshift] using xi_eq_cfStep (fun _ => d) hs

theorem xi_constant_quadratic (d : Digit) {s : ℝ} (hs : s ∈ parameterInterval) :
    (xi (fun _ => d) s) ^ 2 - cfDiagonal d s * xi (fun _ => d) s + 1 = 0 := by
  have hden0 : cfDiagonal d s - xi (fun _ => d) s ≠ 0 :=
    ne_of_gt (by linarith [cfDenominator_gt hs (xi_mem_tailInterval (fun _ => d) hs) d])
  have h := xi_constant_fixedpoint d hs
  unfold cfStep at h
  have h' := (eq_div_iff hden0).mp h
  nlinarith

end SingleTuran.Endpoint
