/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.Classes
public import SingleSpectrum.Turan.Spectrum
public import SingleSpectrum.Lagrangian.DenseProduct

/-! # The finite-product approximation criterion

All finite products, ordinary Turán densities, and Lagrangians are the actual
objects already defined in this project. The still-unproved general direction
of Lemma 2.1 is an explicit `DensityLagrangianBridge` argument.
-/

@[expose] public section

namespace SingleSpectrum
open Set Filter RGraph
open scoped Topology

theorem denseProduct_turanDensity_bounds {r N : ℕ} {d : ℝ}
    (hbridge : DensityLagrangianBridge r) (P : HypergraphClass r)
    (hclosed : HomClosed P) (hproduct : HighProductExclusion P d)
    (hvalues : (ClassLagrangianValues P).Nonempty)
    (hsup : sSup (ClassLagrangianValues P) = d)
    (hr : 0 < r) (hd : 0 ≤ d) (hN : r ≤ N)
    (hfactor : d * (N : ℝ) ^ r < (N.descFactorial r : ℝ)) :
    d ≤ (denseProduct r N d).turanDensity ∧
      (denseProduct r N d).turanDensity ≤ d * (N : ℝ) ^ r / (N.descFactorial r : ℝ) := by
  have : Nonempty (DenseGraph r N d) := denseGraph_nonempty hfactor
  have hnot : ¬ P (denseProduct r N d) :=
    hproduct (DenseGraph r N d) (fun _ => Fin N) (fun H => H.val)
      (fun H => H.lt_lagrangian (by omega))
  have hedge := denseProduct_edges_nonempty hd hfactor
  constructor
  · nth_rw 1 [← hsup]
    apply csSup_le hvalues
    rintro x ⟨n, T, hT, rfl⟩
    apply lagrangian_le_turanDensity_of_noHom
    rintro ⟨f⟩
    exact hnot (hclosed f hT)
  · rw [hbridge _ hedge]
    apply csSup_le (homAvoidingLagrangianValues_nonempty hedge)
    rintro x ⟨n, T, hT, rfl⟩
    exact T.lagrangian_le_of_not_hom_denseProduct hd hN hT

theorem tendsto_denseProduct_upper (r : ℕ) (d : ℝ) :
    Tendsto (fun N : ℕ => d * (N : ℝ) ^ r / (N.descFactorial r : ℝ)) atTop (𝓝 d) := by
  have h : Tendsto (fun N : ℕ => (N.descFactorial r : ℝ) / (N : ℝ) ^ r)
      atTop (𝓝 1) := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] using
      tendsto_factorial_choose_div_pow r
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    (tendsto_const_nhds.mul (h.inv₀ (by norm_num)) :
      Tendsto (fun N : ℕ => d * ((N.descFactorial r : ℝ) / (N : ℝ) ^ r)⁻¹)
        atTop (𝓝 (d * (1 : ℝ)⁻¹)))

theorem eventually_denseProduct_parameters {r : ℕ} {d : ℝ} (hd : d < 1) :
    ∀ᶠ N : ℕ in atTop, r ≤ N ∧
      d * (N : ℝ) ^ r < (N.descFactorial r : ℝ) := by
  have h : Tendsto (fun N : ℕ => (N.descFactorial r : ℝ) / (N : ℝ) ^ r)
      atTop (𝓝 1) := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] using
      tendsto_factorial_choose_div_pow r
  filter_upwards [eventually_ge_atTop (max r 1), (tendsto_order.1 h).1 d hd] with N hN hratio
  refine ⟨(le_max_left r 1).trans hN, ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact (lt_div_iff₀ (pow_pos hn r)).mp hratio

/-- Lemma 2.2, conditional only on its class hypotheses and the explicit
general density--Lagrangian bridge. -/
theorem mem_closedSpectrum_of_product_criterion {r : ℕ} {d : ℝ}
    (hbridge : DensityLagrangianBridge r) (P : HypergraphClass r)
    (hclosed : HomClosed P) (hproduct : HighProductExclusion P d)
    (hvalues : (ClassLagrangianValues P).Nonempty)
    (hsup : sSup (ClassLagrangianValues P) = d)
    (hr : 0 < r) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    d ∈ closedSingleTuranSpectrum r := by
  have hp := eventually_denseProduct_parameters (r := r) hd1
  have hb : ∀ᶠ N : ℕ in atTop,
      d ≤ (denseProduct r N d).turanDensity ∧
        (denseProduct r N d).turanDensity ≤ d * (N : ℝ) ^ r / (N.descFactorial r : ℝ) := by
    filter_upwards [hp] with N hN
    exact denseProduct_turanDensity_bounds hbridge P hclosed hproduct hvalues hsup hr hd0 hN.1 hN.2
  have hlim : Tendsto (fun N : ℕ => (denseProduct r N d).turanDensity) atTop (𝓝 d) :=
    tendsto_const_nhds.squeeze' (tendsto_denseProduct_upper r d)
      (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))
  apply (isClosed_closedSingleTuranSpectrum r).mem_of_tendsto hlim
  filter_upwards [hp] with N hN
  exact singleTuranSpectrum_subset_closure r
    (turanDensity_mem_singleTuranSpectrum (denseProduct_edges_nonempty hd0 hN.2))

end SingleSpectrum
