/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCoefficientTopology

/-! # Analysis of the actual fixed coefficient cube

All finite-prefix error bounds and continuity assertions are for the actual
repeated-list coefficients, with a uniform error over the full cube.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set Filter
open scoped Topology BigOperators

namespace CoefficientData

attribute [local irreducible] muOne muTwo gamma nu beta

theorem seed_transform_gain_le (c : CoefficientData seedL seedM) :
    c.beta ^ 2 / c.nu ≤ (1 / 8192 : ℝ) := by
  apply (div_le_iff₀ c.seed_nu_pos).mpr
  have hβ := c.seed_beta_mem
  have hν := c.seed_nu_mem.1
  have hsq : c.beta ^ 2 ≤ 4 := by nlinarith [hβ.1, hβ.2]
  linarith

theorem seed_finitePsi_error (c : CoefficientData seedL seedM)
    (ω : ℕ → Digit) (n : ℕ) :
    0 ≤ c.infinitePsi ω - c.finitePsi ω n ∧
      c.infinitePsi ω - c.finitePsi ω n ≤
        (1 / 8192 : ℝ) * ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n) := by
  have h := Endpoint.finitePsi_error (μ₁ := c.muOne) (μ₂ := c.muTwo)
    c.seed_nu_pos c.seed_beta_mem.1 c.seed_ratio_mem ω n
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right c.seed_transform_gain_le (by positivity))⟩

theorem seed_continuous_infinitePsi :
    Continuous (fun p : (ℕ → Digit) × CoefficientData seedL seedM => p.2.infinitePsi p.1) :=
  continuous_infinitePsi_of_bounds
    (fun p : (ℕ → Digit) × CoefficientData seedL seedM => p.2) (fun p => p.1)
    continuous_snd continuous_fst (fun p => p.2.seed_nu_pos)
    (fun p => p.2.seed_beta_mem.1) (fun p => p.2.seed_ratio_mem)

theorem seed_continuous_finitePsi (n : ℕ) :
    Continuous (fun p : (ℕ → Digit) × CoefficientData seedL seedM => p.2.finitePsi p.1 n) :=
  continuous_finitePsi_of_bounds
    (fun p : (ℕ → Digit) × CoefficientData seedL seedM => p.2) (fun p => p.1)
    continuous_snd continuous_fst (fun p => p.2.seed_nu_pos)
    (fun p => p.2.seed_beta_mem.1) (fun p => p.2.seed_ratio_mem) n

theorem seed_tendstoUniformly_finitePsi :
    TendstoUniformly
      (fun n : ℕ => fun p : (ℕ → Digit) × CoefficientData seedL seedM => p.2.finitePsi p.1 n)
      (fun p => p.2.infinitePsi p.1) atTop := by
  have hlim : Tendsto
      (fun n : ℕ => (1 / 8192 : ℝ) * ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n)) atTop (𝓝 0) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num : (9 / 16 : ℝ) < 1)
    simpa using (hq.const_mul (3 / 4 : ℝ)).const_mul (1 / 8192 : ℝ)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn
  intro p
  have h := p.2.seed_finitePsi_error p.1 n
  rw [Real.dist_eq, abs_of_nonneg h.1]
  exact h.2.trans_lt hn

theorem seed_tendsto_finitePsi (c : CoefficientData seedL seedM) (ω : ℕ → Digit) :
    Tendsto (c.finitePsi ω) atTop (𝓝 (c.infinitePsi ω)) :=
  seed_tendstoUniformly_finitePsi.tendsto_at (ω, c)

theorem seed_monotone_finitePsi (c : CoefficientData seedL seedM) (ω : ℕ → Digit) :
    Monotone (c.finitePsi ω) :=
  monotone_finitePsi c.seed_nu_pos c.seed_beta_mem.1 c.seed_ratio_mem ω

theorem seed_monotone_infinitePsi (c : CoefficientData seedL seedM) :
    Monotone c.infinitePsi :=
  psi_monotone_digits c.seed_nu_pos c.seed_beta_mem.1 c.seed_ratio_mem

theorem seed_infinitePsi_adjacent_prefix_overlap (c : CoefficientData seedL seedM)
    (ω : ℕ → Digit) (n : ℕ) {d e : Digit} (hde : e.val = d.val + 1) :
    c.infinitePsi (cfSplice ω n (cfCons e (fun _ => (0 : Digit)))) ≤
      c.infinitePsi (cfSplice ω n (cfCons d (fun _ => (9 : Digit)))) :=
  psi_adjacent_prefix_overlap c.seed_nu_pos c.seed_beta_mem.1 c.seed_ratio_mem ω n hde

theorem seed_infinitePsi_constant_gap (c : CoefficientData seedL seedM) :
    c.infinitePsi (fun _ => (0 : Digit)) < c.infinitePsi (fun _ => (9 : Digit)) := by
  have hβ : 0 < c.beta := by linarith [c.beta_bounds.1]
  exact psi_constant_strict_gap (μ₁ := c.muOne) (μ₂ := c.muTwo)
    (γ := c.gamma) c.seed_nu_pos hβ c.seed_ratio_mem

theorem seed_infinitePsi_pos (c : CoefficientData seedL seedM) (ω : ℕ → Digit) :
    0 < c.infinitePsi ω := by
  have hξ := (xi_mem_tailInterval ω c.seed_ratio_mem).1
  have hν := c.seed_nu_pos
  have hβ := c.seed_beta_mem.1
  have hfrac : 0 ≤ c.beta ^ 2 * xi ω (c.gamma / c.nu) /
      (c.nu + 2 * c.beta * xi ω (c.gamma / c.nu)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hξ)
      (add_nonneg hν.le (mul_nonneg (mul_nonneg (by norm_num) hβ) hξ))
  unfold infinitePsi
  linarith [c.seed_muOne_lower, c.seed_muTwo_lower, c.seed_gamma_mem.1]

/-- The actual coefficient map on a common feasible domain supplies every
coefficient hypothesis of the analytic common-maximum construction. -/
noncomputable def phiData {K : Type*} [TopologicalSpace K]
    (c : K → CoefficientData seedL seedM) (base coefficient : K → ℝ)
    (hc : Continuous c) (hbase : Continuous base) (hcoef : Continuous coefficient)
    (hcoefnonneg : ∀ p, 0 ≤ coefficient p) : PhiData K :=
  phiDataOfBounds c base coefficient hc hbase hcoef hcoefnonneg
    (fun p => (c p).seed_nu_pos) (fun p => (c p).seed_beta_mem.1)
    (fun p => (c p).seed_ratio_mem)

@[simp] theorem phiData_objective {K : Type*} [TopologicalSpace K]
    (c : K → CoefficientData seedL seedM) (base coefficient : K → ℝ)
    (hc : Continuous c) (hbase : Continuous base) (hcoef : Continuous coefficient)
    (hcoefnonneg : ∀ p, 0 ≤ coefficient p) (ω : ℕ → Digit) (p : K) :
    (phiData c base coefficient hc hbase hcoef hcoefnonneg).objective ω p =
      base p + coefficient p * (c p).infinitePsi ω := rfl

@[simp] theorem phiData_finiteObjective {K : Type*} [TopologicalSpace K]
    (c : K → CoefficientData seedL seedM) (base coefficient : K → ℝ)
    (hc : Continuous c) (hbase : Continuous base) (hcoef : Continuous coefficient)
    (hcoefnonneg : ∀ p, 0 ≤ coefficient p) (ω : ℕ → Digit) (n : ℕ) (p : K) :
    (phiData c base coefficient hc hbase hcoef hcoefnonneg).finiteObjective ω n p =
      base p + coefficient p * (c p).finitePsi ω n := rfl

end CoefficientData

end SingleTuran.Endpoint
