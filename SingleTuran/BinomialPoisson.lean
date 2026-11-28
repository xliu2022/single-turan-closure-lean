/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
The variable-parameter limit proof is adapted from work copyright (c) 2026 Yi Yuan.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu, Yi Yuan
-/
module

public import SingleTuran.PoissonProfile
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Sequences

/-! # Binomial–Poisson convergence of profile maxima

For a fixed finite count set, the maximum binomial probability has an
optimizer whose mean is at most the largest permitted count.  This reduces
the maximum-convergence argument to a fixed compact interval.  It proves
the same statement as Lemma 7.1 without a probabilistic tail estimate.

The variable-parameter scalar limit below follows the proof of Yi Yuan in
mathlib's `Probability/Distributions/Poisson/PoissonLimitThm.lean` at the
pinned revision.  We use its analysis dependencies directly, so the present
finite-sum development does not require the measure-valued distributions.
-/

@[expose] public section

namespace SingleTuran

open Set Filter Function
open scoped BigOperators Topology

private theorem tendsto_parameter_zero {p : ℕ → ℝ} {t : ℝ}
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 t)) :
    Tendsto p atTop (𝓝 0) := by
  have heq : (fun n : ℕ => ((n : ℝ) * p n) * (1 / (n : ℝ))) =ᶠ[atTop] p := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  simpa using (ht.mul tendsto_one_div_atTop_nhds_zero_nat).congr' heq

open Asymptotics in
theorem tendsto_binomialWeight_of_mean {p : ℕ → ℝ} {t : ℝ} (j : ℕ)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 t)) :
    Tendsto (fun n => binomialWeight n j (p n)) atTop (𝓝 (poissonWeight j t)) := by
  have hchoose : Tendsto (fun n => (n.choose j : ℝ) * p n ^ j) atTop
      (𝓝 (t ^ j / (j.factorial : ℝ))) := by
    have hequiv : (fun n => (n.choose j : ℝ) * p n ^ j) ~[atTop]
        (fun n : ℕ => (((n : ℝ) * p n) ^ j) / (j.factorial : ℝ)) := by
      calc
        _ ~[atTop] (fun n : ℕ => ((n : ℝ) ^ j / (j.factorial : ℝ)) * p n ^ j) :=
          (isEquivalent_choose j).mul IsEquivalent.refl
        _ ~[atTop] (fun n : ℕ => (((n : ℝ) * p n) ^ j) / (j.factorial : ℝ)) :=
          EventuallyEq.isEquivalent (.of_eq (by ext n; rw [mul_pow]; ring))
    apply (IsEquivalent.tendsto_nhds_iff hequiv).mpr
    exact (ht.pow j).div_const _
  have hp0 := tendsto_parameter_zero ht
  have hphalf : ∀ᶠ n in atTop, p n < 1 / 2 :=
    hp0.eventually (Iio_mem_nhds (by norm_num))
  have heq : (fun n => (1 - p n) ^ (n - j)) =ᶠ[atTop]
      (fun n => (1 - p n) ^ n * ((1 - p n) ^ j)⁻¹) := by
    filter_upwards [eventually_ge_atTop j, hphalf] with n hn hp
    rw [pow_sub₀ _ (by linarith : 1 - p n ≠ 0) hn]
  have hpower : Tendsto (fun n => (1 - p n) ^ (n - j)) atTop (𝓝 (Real.exp (-t))) := by
    have hexp : Tendsto (fun n => (1 - p n) ^ n) atTop (𝓝 (Real.exp (-t))) := by
      apply Real.tendsto_one_add_pow_exp_of_tendsto
      simpa only [mul_neg] using ht.neg
    have hinv : Tendsto (fun n => ((1 - p n) ^ j)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      have hbase : Tendsto (fun n => 1 - p n) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp0
      simpa using (hbase.pow j).inv₀ (by simp)
    simpa only [mul_one] using (hexp.mul hinv).congr' heq.symm
  have hvalue : (t ^ j / (j.factorial : ℝ)) * Real.exp (-t) = poissonWeight j t := by
    unfold poissonWeight
    ring
  simpa only [binomialWeight, hvalue] using hchoose.mul hpower

theorem tendsto_binomialWeight_scaled {t : ℕ → ℝ} {a : ℝ} (j : ℕ)
    (ht : Tendsto t atTop (𝓝 a)) :
    Tendsto (fun n => binomialWeight n j (t n / (n : ℝ))) atTop (𝓝 (poissonWeight j a)) := by
  apply tendsto_binomialWeight_of_mean
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

private theorem tendsto_extend_strictMono {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (Function.extend φ u (fun _ => a)) atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu ε hε
  refine ⟨φ K, ?_⟩
  intro n hn
  by_cases h : ∃ k, φ k = n
  · obtain ⟨k, rfl⟩ := h
    rw [hφ.injective.extend_apply]
    exact hK k (hφ.le_iff_le.mp hn)
  · rw [Function.extend_apply' _ _ _ h]
    simpa using hε

theorem tendsto_binomialWeight_scaled_subseq {t : ℕ → ℝ} {a : ℝ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (j : ℕ)
    (ht : Tendsto t atTop (𝓝 a)) :
    Tendsto (fun n => binomialWeight (φ n) j (t n / (φ n : ℝ)))
      atTop (𝓝 (poissonWeight j a)) := by
  have h := (tendsto_binomialWeight_scaled j (tendsto_extend_strictMono ht hφ)).comp
    hφ.tendsto_atTop
  simpa only [Function.comp_def, hφ.injective.extend_apply] using h

theorem tendsto_profilePolynomial_scaled (E : Finset ℕ) {t : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto t atTop (𝓝 a)) :
    Tendsto (fun n => profilePolynomial n E (fun _ => 1) (t n / (n : ℝ)))
      atTop (𝓝 (poissonProfile E a)) := by
  simpa only [profilePolynomial, poissonProfile, one_mul] using
    tendsto_finsetSum E (fun j _ => tendsto_binomialWeight_scaled j ht)

theorem tendsto_profilePolynomial_scaled_subseq (E : Finset ℕ)
    {t : ℕ → ℝ} {a : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (ht : Tendsto t atTop (𝓝 a)) :
    Tendsto (fun n => profilePolynomial (φ n) E (fun _ => 1) (t n / (φ n : ℝ)))
      atTop (𝓝 (poissonProfile E a)) := by
  simpa only [profilePolynomial, poissonProfile, one_mul] using
    tendsto_finsetSum E (fun j _ => tendsto_binomialWeight_scaled_subseq hφ j ht)

theorem hasDerivAt_binomialWeight (r j : ℕ) (p : ℝ) :
    HasDerivAt (binomialWeight r j)
      ((r.choose j : ℝ) * ((j : ℝ) * p ^ (j - 1) * (1 - p) ^ (r - j) -
        ((r - j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (r - j - 1))) p := by
  have h := (((hasDerivAt_id p).pow j).mul
    (((hasDerivAt_const p 1).sub (hasDerivAt_id p)).pow (r - j))).const_mul
      (r.choose j : ℝ)
  convert h using 1
  · ext x
    simp only [binomialWeight, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
    ring
  · simp only [Pi.pow_apply, Pi.sub_apply, id_eq, mul_one, zero_sub]
    ring

private theorem cast_mul_pow_pred_mul (n : ℕ) (x : ℝ) :
    (n : ℝ) * x ^ (n - 1) * x = (n : ℝ) * x ^ n := by
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ, mul_assoc]

/-- Each term decreases once the mean passes the largest allowed count. -/
theorem antitoneOn_binomialWeight_above_mean {r j k : ℕ} (hjk : j ≤ k)
    (hkr : k + 1 ≤ r) :
    AntitoneOn (binomialWeight r j) (Icc ((k : ℝ) / (r : ℝ)) 1) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hjr : j ≤ r := by omega
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (by unfold binomialWeight; fun_prop)
    (fun p _ => (hasDerivAt_binomialWeight r j p).differentiableAt.differentiableWithinAt) ?_
  intro p hp
  rw [interior_Icc] at hp
  have hp0 : 0 < p := (div_nonneg (Nat.cast_nonneg k) hr0.le).trans_lt hp.1
  have hq0 : 0 < 1 - p := sub_pos.mpr hp.2
  have hmean : (k : ℝ) ≤ (r : ℝ) * p := by
    have h := (div_le_iff₀ hr0).mp hp.1.le
    simpa only [mul_comm] using h
  have hbracket : (j : ℝ) - (r : ℝ) * p ≤ 0 := by
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  rw [(hasDerivAt_binomialWeight r j p).deriv]
  apply nonpos_of_mul_nonpos_left (b := p * (1 - p)) _ (mul_pos hp0 hq0)
  have hid : ((r.choose j : ℝ) * ((j : ℝ) * p ^ (j - 1) * (1 - p) ^ (r - j) -
        ((r - j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (r - j - 1))) * (p * (1 - p)) =
      (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j) * ((j : ℝ) - (r : ℝ) * p) := by
    calc
      _ = (r.choose j : ℝ) *
        (((j : ℝ) * p ^ (j - 1) * p) * (1 - p) ^ (r - j) * (1 - p) -
         p ^ j * (((r - j : ℕ) : ℝ) * (1 - p) ^ (r - j - 1) * (1 - p)) * p) := by ring
      _ = _ := by
        rw [cast_mul_pow_pred_mul, cast_mul_pow_pred_mul, Nat.cast_sub hjr]
        ring
  rw [hid]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbracket

/-- A maximizing mean can always be chosen in a fixed compact interval. -/
theorem kappa_attained_with_bounded_mean (E : Finset ℕ) {r : ℕ}
    (hr : E.sup id + 1 ≤ r) :
    ∃ t ∈ Icc (0 : ℝ) ((E.sup id : ℕ) : ℝ),
      profilePolynomial r E (fun _ => 1) (t / (r : ℝ)) = kappa r E := by
  let k := E.sup id
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hkr : (k : ℝ) ≤ r := by exact_mod_cast (by omega : k ≤ r)
  have hp0 : (k : ℝ) / (r : ℝ) ∈ Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hr0.le, (div_le_one hr0).mpr hkr⟩
  obtain ⟨p, hp, hmax⟩ := profileMaximum_attained r E (fun _ => 1)
  by_cases hpk : p ≤ (k : ℝ) / (r : ℝ)
  · refine ⟨(r : ℝ) * p, ⟨mul_nonneg hr0.le hp.1, ?_⟩, ?_⟩
    · have h := (le_div_iff₀ hr0).mp hpk
      simpa only [mul_comm] using h
    · have heq : (r : ℝ) * p / (r : ℝ) = p := by field_simp
      simpa only [heq, kappa] using hmax
  · refine ⟨k, ⟨Nat.cast_nonneg _, le_rfl⟩, ?_⟩
    have hanti : profilePolynomial r E (fun _ => 1) p ≤
        profilePolynomial r E (fun _ => 1) ((k : ℝ) / (r : ℝ)) := by
      simp only [profilePolynomial, one_mul]
      apply Finset.sum_le_sum
      intro j hj
      exact antitoneOn_binomialWeight_above_mean (Finset.le_sup hj) hr
        ⟨le_rfl, hp0.2⟩ ⟨(lt_of_not_ge hpk).le, hp.2⟩ (lt_of_not_ge hpk).le
    exact le_antisymm (profilePolynomial_le_maximum r E (fun _ => 1) hp0)
      (by simpa only [hmax, kappa] using hanti)

/-- Lemma 7.1: the actual maxima converge to the supremum of the actual
finite Poisson profile sum over all nonnegative means. -/
theorem tendsto_kappa_poissonMaximum (E : Finset ℕ) :
    Tendsto (fun r : ℕ => kappa r E) atTop (𝓝 (poissonMaximum E)) := by
  classical
  let k := E.sup id
  have hex : ∀ r : ℕ, ∃ t : ℝ, t ∈ Icc 0 (k : ℝ) ∧
      (k + 1 ≤ r → profilePolynomial r E (fun _ => 1) (t / (r : ℝ)) = kappa r E) := by
    intro r
    by_cases hr : k + 1 ≤ r
    · obtain ⟨t, ht, hval⟩ := kappa_attained_with_bounded_mean E hr
      exact ⟨t, ht, fun _ => hval⟩
    · exact ⟨0, ⟨le_rfl, Nat.cast_nonneg _⟩, fun h => (hr h).elim⟩
  choose t ht hval using hex
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hnsms⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨a, ha, ks, hks, hlimt⟩ :=
    isCompact_Icc.tendsto_subseq (fun n => ht (ns (ms n)))
  let φ : ℕ → ℕ := fun n => ns (ms (ks n))
  have hφ : StrictMono φ := hnsms.comp hks
  have hlim : Tendsto (fun n => profilePolynomial (φ n) E (fun _ => 1)
      (t (φ n) / (φ n : ℝ))) atTop (𝓝 (poissonProfile E a)) :=
    tendsto_profilePolynomial_scaled_subseq E hφ hlimt
  have hlimK : Tendsto (fun n => kappa (φ n) E) atTop (𝓝 (poissonProfile E a)) := by
    apply hlim.congr'
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (k + 1))] with n hn
    exact hval (φ n) hn
  have hlower : ∀ s : ℝ, 0 ≤ s → poissonProfile E s ≤ poissonProfile E a := by
    intro s hs
    have hpoint : Tendsto (fun n => profilePolynomial (φ n) E (fun _ => 1)
        (s / (φ n : ℝ))) atTop (𝓝 (poissonProfile E s)) :=
      (tendsto_profilePolynomial_scaled E (tendsto_const_nhds (x := s))).comp hφ.tendsto_atTop
    have hineq : ∀ᶠ n in atTop, profilePolynomial (φ n) E (fun _ => 1)
        (s / (φ n : ℝ)) ≤ kappa (φ n) E := by
      obtain ⟨N, hN⟩ := exists_nat_gt s
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (N + 1))] with n hn
      have hr0 : (0 : ℝ) < φ n := by exact_mod_cast (by omega : 0 < φ n)
      have hsr : s ≤ (φ n : ℝ) := hN.le.trans (by exact_mod_cast (by omega : N ≤ φ n))
      exact profilePolynomial_le_maximum (φ n) E (fun _ => 1)
        ⟨div_nonneg hs hr0.le, (div_le_one hr0).mpr hsr⟩
    exact le_of_tendsto_of_tendsto hpoint hlimK hineq
  have heq : poissonProfile E a = poissonMaximum E :=
    le_antisymm (poissonProfile_le_maximum E ha.1) (poissonMaximum_le hlower)
  refine ⟨ms ∘ ks, ?_⟩
  simpa only [Function.comp_apply, φ, heq] using hlimK

end SingleTuran
