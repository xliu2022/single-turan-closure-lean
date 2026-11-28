/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.DensityBridge
public import SingleSpectrum.Turan.ProductCriterion

/-! # Product separation for arbitrary classes of templates

This is the quantitative separation lemma of the uploaded draft.  A template
class need not itself be closed under inverse homomorphisms.  Its exclusion
hypothesis directly forbids a homomorphism from every product of factors of
Lagrangian greater than the target value.

The ordinary Turán density appearing below is defined from injective-copy
extremal numbers.  Its identification with the homomorphism-free Lagrangian
supremum is the proved theorem `SingleSpectrum.densityLagrangianBridge`.
-/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum SingleSpectrum.RGraph
open scoped Topology

/-- The falling-factorial normalization `c(r,N) = (N)_r / N^r`. -/
noncomputable def samplingFactor (r N : ℕ) : ℝ :=
  (N.descFactorial r : ℝ) / (N : ℝ) ^ r

/-- The direct no-map hypothesis from the separation lemma. -/
def TemplateProductExclusion {r : ℕ} (D : HypergraphClass r) (z : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)),
    (∀ i, z < (H i).lagrangian) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (T : RGraph r W),
      D T → ¬ Nonempty (Hom (RGraph.pi H) T)

private theorem classValues_nonempty_of_sup_pos {r : ℕ} (D : HypergraphClass r)
    {z : ℝ} (hz : 0 < z) (hsup : sSup (ClassLagrangianValues D) = z) :
    (ClassLagrangianValues D).Nonempty := by
  by_contra h
  have hempty := Set.not_nonempty_iff_eq_empty.mp h
  rw [hempty, Real.sSup_empty] at hsup
  exact hz.ne' hsup.symm

/-- Quantitative separation before rewriting the normalization as `c(r,N)`. -/
theorem separation_bounds_raw {r N : ℕ} {z : ℝ}
    (D : HypergraphClass r)
    (hexclude : TemplateProductExclusion D z)
    (hsup : sSup (ClassLagrangianValues D) = z)
    (hr : 0 < r) (hz : 0 < z) (hrN : r ≤ N)
    (hfactor : z * (N : ℝ) ^ r < (N.descFactorial r : ℝ)) :
    (denseProduct r N z).edges.Nonempty ∧
      z ≤ (denseProduct r N z).turanDensity ∧
      (denseProduct r N z).turanDensity ≤
        z * (N : ℝ) ^ r / (N.descFactorial r : ℝ) := by
  let : Nonempty (DenseGraph r N z) := denseGraph_nonempty hfactor
  have hedge := denseProduct_edges_nonempty hz.le hfactor
  refine ⟨hedge, ?_, ?_⟩
  · nth_rw 1 [← hsup]
    apply csSup_le (classValues_nonempty_of_sup_pos D hz hsup)
    rintro x ⟨n, T, hT, rfl⟩
    exact lagrangian_le_turanDensity_of_noHom
      (hexclude (DenseGraph r N z) (fun _ => Fin N) (fun H => H.val)
        (fun H => H.lt_lagrangian (by omega)) T hT)
  · rw [turanDensity_eq_homAvoidingLagrangianSup hedge]
    apply csSup_le (homAvoidingLagrangianValues_nonempty hedge)
    rintro x ⟨n, T, hT, rfl⟩
    exact T.lagrangian_le_of_not_hom_denseProduct hz.le hrN hT

/-- Lemma 2.1 of the draft: the concrete finite product is a single forbidden
hypergraph with `z ≤ π(W_N) ≤ z / c(r,N)`. -/
theorem separation_bounds {r N : ℕ} {z : ℝ}
    (D : HypergraphClass r)
    (hexclude : TemplateProductExclusion D z)
    (hsup : sSup (ClassLagrangianValues D) = z)
    (hr : 0 < r) (hz : 0 < z) (hN : z < samplingFactor r N) :
    (denseProduct r N z).edges.Nonempty ∧
      z ≤ (denseProduct r N z).turanDensity ∧
      (denseProduct r N z).turanDensity ≤ z / samplingFactor r N := by
  have hfacpos : (0 : ℝ) < (N.descFactorial r : ℝ) := by
    by_contra h
    have hzero : (N.descFactorial r : ℝ) = 0 :=
      le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    have hneg : z < 0 := by simpa [samplingFactor, hzero] using hN
    exact (not_lt_of_ge hz.le) hneg
  have hrN : r ≤ N := Nat.descFactorial_pos.mp (by exact_mod_cast hfacpos)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hr hrN)
  have hfactor : z * (N : ℝ) ^ r < (N.descFactorial r : ℝ) :=
    (lt_div_iff₀ (pow_pos hNpos r)).mp hN
  obtain ⟨hedge, hlo, hhi⟩ := separation_bounds_raw D hexclude hsup hr hz hrN hfactor
  refine ⟨hedge, hlo, ?_⟩
  simpa [samplingFactor, div_div_eq_mul_div] using hhi

/-- The separation construction converges to the prescribed supremum. -/
theorem separation_density_tendsto {r : ℕ} {z : ℝ}
    (D : HypergraphClass r)
    (hexclude : TemplateProductExclusion D z)
    (hsup : sSup (ClassLagrangianValues D) = z)
    (hr : 0 < r) (hz0 : 0 < z) (hz1 : z < 1) :
    Tendsto (fun N : ℕ => (denseProduct r N z).turanDensity) atTop (𝓝 z) := by
  have hb : ∀ᶠ N : ℕ in atTop,
      z ≤ (denseProduct r N z).turanDensity ∧
        (denseProduct r N z).turanDensity ≤
          z * (N : ℝ) ^ r / (N.descFactorial r : ℝ) := by
    filter_upwards [eventually_denseProduct_parameters (r := r) hz1] with N hN
    exact (separation_bounds_raw D hexclude hsup hr hz0 hN.1 hN.2).2
  exact tendsto_const_nhds.squeeze' (tendsto_denseProduct_upper r z)
    (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))

/-- The conclusion of the separation lemma for the actual ordinary spectrum. -/
theorem separation_mem_closedSpectrum {r : ℕ} {z : ℝ}
    (D : HypergraphClass r)
    (hexclude : TemplateProductExclusion D z)
    (hsup : sSup (ClassLagrangianValues D) = z)
    (hr : 0 < r) (hz0 : 0 < z) (hz1 : z < 1) :
    z ∈ closedSingleTuranSpectrum r := by
  apply (isClosed_closedSingleTuranSpectrum r).mem_of_tendsto
    (separation_density_tendsto D hexclude hsup hr hz0 hz1)
  filter_upwards [eventually_denseProduct_parameters (r := r) hz1] with N hN
  exact singleTuranSpectrum_subset_closure r
    (turanDensity_mem_singleTuranSpectrum (denseProduct_edges_nonempty hz0.le hN.2))

end SingleTuran
