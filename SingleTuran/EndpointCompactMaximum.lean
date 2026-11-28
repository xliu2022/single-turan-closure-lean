/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Actual maxima on one common compact domain

The supremum below is proved to be attained for every continuous objective.
Pointwise bounds, monotonicity, and uniform approximation therefore pass to
these actual maxima. A compact set can be used as the domain via its subtype.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set Filter
open scoped Topology

noncomputable def compactMaximum {K : Type*} (f : K → ℝ) : ℝ := sSup (range f)

section Compact

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]

theorem compactMaximum_attained {f : K → ℝ} (hf : Continuous f) :
    ∃ p, f p = compactMaximum f := by
  have hm := (isCompact_range hf).sSup_mem (range_nonempty f)
  exact hm

theorem le_compactMaximum {f : K → ℝ} (hf : Continuous f) (p : K) :
    f p ≤ compactMaximum f :=
  le_csSup (isCompact_range hf).bddAbove (mem_range_self p)

theorem compactMaximum_le {f : K → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ p, f p ≤ c) : compactMaximum f ≤ c := by
  obtain ⟨p, hp⟩ := compactMaximum_attained hf
  rw [← hp]
  exact h p

theorem compactMaximum_mono {f g : K → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p, f p ≤ g p) : compactMaximum f ≤ compactMaximum g :=
  compactMaximum_le hf (fun p => (h p).trans (le_compactMaximum hg p))

theorem compactMaximum_sub_le {f g : K → ℝ} (hf : Continuous f) (hg : Continuous g)
    {c : ℝ} (h : ∀ p, f p - g p ≤ c) : compactMaximum f - compactMaximum g ≤ c := by
  obtain ⟨p, hp⟩ := compactMaximum_attained hf
  have hpoint := h p
  have hmax := le_compactMaximum hg p
  rw [hp] at hpoint
  linarith

theorem abs_compactMaximum_sub_le {f g : K → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    {c : ℝ} (h : ∀ p, |f p - g p| ≤ c) :
    |compactMaximum f - compactMaximum g| ≤ c := by
  apply abs_le.mpr
  constructor
  · have h' := compactMaximum_sub_le hg hf (fun p => by
      have hp := (abs_le.mp (h p)).1
      linarith)
    linarith
  · exact compactMaximum_sub_le hf hg (fun p => (abs_le.mp (h p)).2)

theorem continuous_compactMaximum {A : Type*} [TopologicalSpace A]
    {F : A → K → ℝ} (hF : Continuous (fun p : A × K => F p.1 p.2)) :
    Continuous (fun a => compactMaximum (F a)) := by
  simpa only [compactMaximum, image_univ] using
    (isCompact_univ : IsCompact (univ : Set K)).continuous_sSup hF

/-- Any common uniform scalar error also bounds the error of the maxima. -/
theorem tendstoUniformly_compactMaximum_of_bound {A : Type*}
    {F : ℕ → A → K → ℝ} {G : A → K → ℝ} {ε : ℕ → ℝ}
    (hF : ∀ n a, Continuous (F n a)) (hG : ∀ a, Continuous (G a))
    (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ n a p, |F n a p - G a p| ≤ ε n) :
    TendstoUniformly (fun n a => compactMaximum (F n a))
      (fun a => compactMaximum (G a)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  filter_upwards [hε.eventually (Iio_mem_nhds hδ)] with n hn
  intro a
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_compactMaximum_sub_le (hF n a) (hG a) (hbound n a)).trans_lt hn

end Compact

end SingleTuran.Endpoint
