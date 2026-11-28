/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointPsi
public import SingleTuran.EndpointSymbolicCover

/-! # The common compact maximum and its symbolic image

The data below describe continuous coefficient functions on one common
domain. The functions `phi` and `finitePhi` are actual suprema, whose
attainment, continuity, approximation, and interval image are proved here.
Instantiating the domain with the localized feasible set and identifying the
finite objective with a graph polynomial are separate graph-specific steps.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set Filter
open scoped Topology

structure PhiData (K : Type*) [TopologicalSpace K] where
  base : K → ℝ
  coefficient : K → ℝ
  mu1 : K → ℝ
  mu2 : K → ℝ
  gamma : K → ℝ
  nu : K → ℝ
  beta : K → ℝ
  continuous_base : Continuous base
  continuous_coefficient : Continuous coefficient
  continuous_mu1 : Continuous mu1
  continuous_mu2 : Continuous mu2
  continuous_gamma : Continuous gamma
  continuous_nu : Continuous nu
  continuous_beta : Continuous beta
  coefficient_nonneg : ∀ p, 0 ≤ coefficient p
  nu_pos : ∀ p, 0 < nu p
  beta_nonneg : ∀ p, 0 ≤ beta p
  ratio_mem : ∀ p, gamma p / nu p ∈ parameterInterval

namespace PhiData

variable {K : Type*} [TopologicalSpace K] (D : PhiData K)

noncomputable def gain (p : K) : ℝ := D.coefficient p * D.beta p ^ 2 / D.nu p

noncomputable def objective (ω : ℕ → Digit) (p : K) : ℝ :=
  D.base p + D.coefficient p * psi (D.mu1 p) (D.mu2 p) (D.gamma p) (D.nu p) (D.beta p) ω

noncomputable def finiteObjective (ω : ℕ → Digit) (n : ℕ) (p : K) : ℝ :=
  D.base p + D.coefficient p * finitePsi (D.mu1 p) (D.mu2 p) (D.gamma p) (D.nu p) (D.beta p) ω n

noncomputable def phi (ω : ℕ → Digit) : ℝ := compactMaximum (D.objective ω)

noncomputable def finitePhi (ω : ℕ → Digit) (n : ℕ) : ℝ :=
  compactMaximum (D.finiteObjective ω n)

theorem continuous_gain : Continuous D.gain :=
  (D.continuous_coefficient.mul (D.continuous_beta.pow 2)).div D.continuous_nu
    (fun p => (D.nu_pos p).ne')

theorem gain_nonneg (p : K) : 0 ≤ D.gain p :=
  div_nonneg (mul_nonneg (D.coefficient_nonneg p) (sq_nonneg _)) (D.nu_pos p).le

theorem continuous_objective :
    Continuous (fun p : (ℕ → Digit) × K => D.objective p.1 p.2) := by
  have hpsi := continuous_psi (D.continuous_mu1.comp continuous_snd)
    (D.continuous_mu2.comp continuous_snd) (D.continuous_gamma.comp continuous_snd)
    (D.continuous_nu.comp continuous_snd) (D.continuous_beta.comp continuous_snd)
    continuous_fst (fun p => D.nu_pos p.2) (fun p => D.beta_nonneg p.2)
    (fun p => D.ratio_mem p.2)
  exact (D.continuous_base.comp continuous_snd).add
    ((D.continuous_coefficient.comp continuous_snd).mul hpsi)

theorem continuous_finiteObjective (n : ℕ) :
    Continuous (fun p : (ℕ → Digit) × K => D.finiteObjective p.1 n p.2) := by
  have hpsi := continuous_finitePsi (D.continuous_mu1.comp continuous_snd)
    (D.continuous_mu2.comp continuous_snd) (D.continuous_gamma.comp continuous_snd)
    (D.continuous_nu.comp continuous_snd) (D.continuous_beta.comp continuous_snd)
    continuous_fst (fun p => D.nu_pos p.2) (fun p => D.beta_nonneg p.2)
    (fun p => D.ratio_mem p.2) n
  exact (D.continuous_base.comp continuous_snd).add
    ((D.continuous_coefficient.comp continuous_snd).mul hpsi)

theorem continuous_objective_fixed (ω : ℕ → Digit) : Continuous (D.objective ω) :=
  D.continuous_objective.comp (continuous_const.prodMk continuous_id)

theorem continuous_finiteObjective_fixed (ω : ℕ → Digit) (n : ℕ) :
    Continuous (D.finiteObjective ω n) :=
  (D.continuous_finiteObjective n).comp (continuous_const.prodMk continuous_id)

theorem finiteObjective_error (ω : ℕ → Digit) (n : ℕ) (p : K) :
    0 ≤ D.objective ω p - D.finiteObjective ω n p ∧
      D.objective ω p - D.finiteObjective ω n p ≤
        D.gain p * ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n) := by
  have h := finitePsi_error (μ₁ := D.mu1 p) (μ₂ := D.mu2 p)
    (D.nu_pos p) (D.beta_nonneg p) (D.ratio_mem p) ω n
  have hid : D.objective ω p - D.finiteObjective ω n p =
      D.coefficient p * (psi (D.mu1 p) (D.mu2 p) (D.gamma p) (D.nu p) (D.beta p) ω -
        finitePsi (D.mu1 p) (D.mu2 p) (D.gamma p) (D.nu p) (D.beta p) ω n) := by
    unfold objective finiteObjective
    ring
  rw [hid]
  refine ⟨mul_nonneg (D.coefficient_nonneg p) h.1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h.2 (D.coefficient_nonneg p)
  convert hmul using 1 <;> unfold gain <;> ring

theorem objective_cylinder_width (ω : ℕ → Digit) (n : ℕ) (p : K) :
    D.objective (cfSplice ω n (fun _ => (9 : Digit))) p -
      D.objective (cfSplice ω n (fun _ => (0 : Digit))) p ≤
        D.gain p * ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n) := by
  have h := psi_cylinder_width (μ₁ := D.mu1 p) (μ₂ := D.mu2 p)
    (D.nu_pos p) (D.beta_nonneg p) (D.ratio_mem p) ω n
  have hmul := mul_le_mul_of_nonneg_left h (D.coefficient_nonneg p)
  unfold objective gain
  convert hmul using 1 <;> ring

section Compact

variable [CompactSpace K] [Nonempty K]

noncomputable def gainMaximum : ℝ := compactMaximum D.gain

theorem gain_le_gainMaximum (p : K) : D.gain p ≤ D.gainMaximum :=
  le_compactMaximum D.continuous_gain p

theorem gainMaximum_nonneg : 0 ≤ D.gainMaximum := by
  obtain ⟨p⟩ := ‹Nonempty K›
  exact (D.gain_nonneg p).trans (D.gain_le_gainMaximum p)

theorem phi_attained (ω : ℕ → Digit) : ∃ p, D.objective ω p = D.phi ω :=
  compactMaximum_attained (D.continuous_objective_fixed ω)

theorem finitePhi_attained (ω : ℕ → Digit) (n : ℕ) :
    ∃ p, D.finiteObjective ω n p = D.finitePhi ω n :=
  compactMaximum_attained (D.continuous_finiteObjective_fixed ω n)

theorem continuous_phi : Continuous D.phi :=
  continuous_compactMaximum D.continuous_objective

theorem continuous_finitePhi (n : ℕ) : Continuous (fun ω => D.finitePhi ω n) :=
  continuous_compactMaximum (D.continuous_finiteObjective n)

theorem monotone_phi : Monotone D.phi := by
  intro ω η hωη
  apply compactMaximum_mono (D.continuous_objective_fixed ω) (D.continuous_objective_fixed η)
  intro p
  unfold objective
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left
    (psi_monotone_digits (D.nu_pos p) (D.beta_nonneg p) (D.ratio_mem p) hωη)
    (D.coefficient_nonneg p)

theorem monotone_finitePhi (ω : ℕ → Digit) : Monotone (D.finitePhi ω) := by
  intro m n hmn
  apply compactMaximum_mono (D.continuous_finiteObjective_fixed ω m)
    (D.continuous_finiteObjective_fixed ω n)
  intro p
  unfold finiteObjective
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left
    (monotone_finitePsi (D.nu_pos p) (D.beta_nonneg p) (D.ratio_mem p) ω hmn)
    (D.coefficient_nonneg p)

theorem finitePhi_error (ω : ℕ → Digit) (n : ℕ) :
    0 ≤ D.phi ω - D.finitePhi ω n ∧
      D.phi ω - D.finitePhi ω n ≤
        D.gainMaximum * ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n) := by
  constructor
  · apply sub_nonneg.mpr
    exact compactMaximum_mono (D.continuous_finiteObjective_fixed ω n)
      (D.continuous_objective_fixed ω) (fun p => sub_nonneg.mp (D.finiteObjective_error ω n p).1)
  · apply compactMaximum_sub_le (D.continuous_objective_fixed ω)
      (D.continuous_finiteObjective_fixed ω n)
    intro p
    exact (D.finiteObjective_error ω n p).2.trans
      (mul_le_mul_of_nonneg_right (D.gain_le_gainMaximum p) (by positivity))

theorem tendsto_error_bound :
    Tendsto (fun n : ℕ => D.gainMaximum * ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n))
      atTop (𝓝 0) := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num : (9 / 16 : ℝ) < 1)
  simpa using (hq.const_mul (3 / 4 : ℝ)).const_mul D.gainMaximum

theorem tendstoUniformly_finitePhi :
    TendstoUniformly (fun n ω => D.finitePhi ω n) D.phi atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [D.tendsto_error_bound.eventually (Iio_mem_nhds hε)] with n hn
  intro ω
  have h := D.finitePhi_error ω n
  rw [Real.dist_eq, abs_of_nonneg h.1]
  exact h.2.trans_lt hn

theorem tendsto_finitePhi (ω : ℕ → Digit) :
    Tendsto (D.finitePhi ω) atTop (𝓝 (D.phi ω)) :=
  D.tendstoUniformly_finitePhi.tendsto_at ω

theorem phi_adjacent_prefix_overlap (ω : ℕ → Digit) (n : ℕ)
    {d e : Digit} (hde : e.val = d.val + 1) :
    D.phi (cfSplice ω n (cfCons e (fun _ => (0 : Digit)))) ≤
      D.phi (cfSplice ω n (cfCons d (fun _ => (9 : Digit)))) := by
  apply compactMaximum_mono (D.continuous_objective_fixed _) (D.continuous_objective_fixed _)
  intro p
  unfold objective
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left
    (psi_adjacent_prefix_overlap (D.nu_pos p) (D.beta_nonneg p) (D.ratio_mem p) ω n hde)
    (D.coefficient_nonneg p)

theorem phi_cylinder_width (ω : ℕ → Digit) (n : ℕ) :
    D.phi (cfSplice ω n (fun _ => (9 : Digit))) -
      D.phi (cfSplice ω n (fun _ => (0 : Digit))) ≤
        D.gainMaximum * ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n) := by
  apply compactMaximum_sub_le (D.continuous_objective_fixed _) (D.continuous_objective_fixed _)
  intro p
  exact (D.objective_cylinder_width ω n p).trans
    (mul_le_mul_of_nonneg_right (D.gain_le_gainMaximum p) (by positivity))

/-- The actual common compact maximum fills the entire interval between
the two constant symbolic sequences. -/
theorem range_phi_eq_interval :
    range D.phi = Icc (D.phi (fun _ => (0 : Digit))) (D.phi (fun _ => (9 : Digit))) :=
  range_eq_Icc_of_symbolic_overlap D.phi D.monotone_phi
    (fun ω n d => D.phi_adjacent_prefix_overlap ω n (by rfl : d.succ.val = d.castSucc.val + 1))
    D.tendsto_error_bound D.phi_cylinder_width

theorem phi_mem_closure_of_finitePhi_mem {S : Set ℝ} (ω : ℕ → Digit)
    (hS : ∀ n, D.finitePhi ω n ∈ S) : D.phi ω ∈ closure S :=
  isClosed_closure.mem_of_tendsto (D.tendsto_finitePhi ω)
    (Eventually.of_forall (fun n => subset_closure (hS n)))

theorem interval_subset_closure_of_finitePhi_mem {S : Set ℝ}
    (hS : ∀ ω n, D.finitePhi ω n ∈ S) :
    Icc (D.phi (fun _ => (0 : Digit))) (D.phi (fun _ => (9 : Digit))) ⊆ closure S := by
  rw [← D.range_phi_eq_interval]
  rintro x ⟨ω, rfl⟩
  exact D.phi_mem_closure_of_finitePhi_mem ω (hS ω)

end Compact

end PhiData

end SingleTuran.Endpoint
