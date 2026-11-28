/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.ThetaAnalysis
public import SingleSpectrum.Turan.DensityBridge

/-! # Scalar and approximation interfaces for ordinary transfer

The transfer formula is the already proved polynomial maximum with second
coefficient one. Ordinary Turan densities are approached by actual finite
homomorphism-avoiding graphs on nonempty vertex sets; complete graphs
supply the second coefficient tending to one. These two limits give the
lower-bound interface for the actual tree construction.
-/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum SingleSpectrum.RGraph
open scoped Topology BigOperators

theorem theta_unit_eq_upsilon {r : ℕ} (hr : 2 ≤ r) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) : theta r b 1 = upsilon r b := by
  simpa only [one_mul, div_one] using
    theta_eq_mul_upsilon hr (by norm_num : (0 : ℝ) < 1) hb.1 hb.2

theorem theta_unit_ge_left {r : ℕ} (hr : 2 ≤ r) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) : b ≤ upsilon r b :=
  le_upsilon hr hb

theorem tendsto_theta_of_tendsto {ι : Type*} {l : Filter ι} (r : ℕ)
    {b c : ι → ℝ} {B C : ℝ}
    (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C)) :
    Tendsto (fun i => theta r (b i) (c i)) l (𝓝 (theta r B C)) :=
  ((continuous_theta r).tendsto (B, C)).comp (hb.prodMk_nhds hc)

/-- Only the uniform-weight lower bound is needed; no closed formula for
the complete graph's Lagrangian is assumed. -/
theorem tendsto_lagrangian_complete (d : ℕ) :
    Tendsto (fun n : ℕ => (RGraph.complete : RGraph d (Fin (n + 1))).lagrangian)
      atTop (𝓝 1) := by
  have hlow (n : ℕ) : (d.factorial : ℝ) * ((n + 1).choose d : ℝ) /
      ((n + 1 : ℕ) : ℝ) ^ d ≤
        (RGraph.complete : RGraph d (Fin (n + 1))).lagrangian := by
    simpa only [Fintype.card_fin, card_complete_edges] using
      (RGraph.complete : RGraph d (Fin (n + 1))).normalized_edge_count_le_lagrangian
  exact ((tendsto_factorial_choose_div_pow d).comp (tendsto_add_atTop_nat 1)).squeeze'
    tendsto_const_nhds (Eventually.of_forall hlow)
    (Eventually.of_forall (fun _ => RGraph.lagrangian_le_one _))

variable {r : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
  {F : RGraph r W}

/-- A threshold below the density is exceeded by an actual avoiding
template on a nonempty vertex set. The zero-density case is included. -/
theorem exists_nonempty_homAvoiding_lagrangian_gt (hF : F.edges.Nonempty)
    {a : ℝ} (ha : a < F.turanDensity) :
    ∃ n : ℕ, ∃ G : RGraph r (Fin (n + 1)),
      ¬ Nonempty (Hom F G) ∧ a < G.lagrangian ∧ G.lagrangian ≤ F.turanDensity := by
  by_cases ha0 : a < 0
  · refine ⟨0, RGraph.empty, ?_, ?_, ?_⟩
    · rintro ⟨f⟩
      obtain ⟨e, he⟩ := hF
      have h := f.map_edge e he
      simpa using h
    · simpa only [lagrangian_empty] using ha0
    · simpa only [lagrangian_empty] using F.turanDensity_nonneg
  · have hasup : a < homAvoidingLagrangianSup F := by
      rwa [← turanDensity_eq_homAvoidingLagrangianSup hF]
    obtain ⟨b, ⟨n, G, hno, hGb⟩, hab⟩ :=
      exists_lt_of_lt_csSup (homAvoidingLagrangianValues_nonempty hF) hasup
    have haG : a < G.lagrangian := by simpa only [hGb] using hab
    cases n with
    | zero =>
      have hzero : G.lagrangian = 0 := lagrangian_of_isEmpty G
      exact False.elim (ha0 (by simpa only [hzero] using haG))
    | succ n =>
      exact ⟨n, G, hno, haG, lagrangian_le_turanDensity_of_noHom hno⟩

/-- A sequence of literal finite nonempty templates approaching the
ordinary density from below, with homomorphism avoidance at every index. -/
theorem exists_nonempty_homAvoiding_lagrangian_sequence (hF : F.edges.Nonempty) :
    ∃ n : ℕ → ℕ, ∃ G : ∀ k, RGraph r (Fin (n k + 1)),
      (∀ k, ¬ Nonempty (Hom F (G k))) ∧
      (∀ k, (G k).lagrangian ≤ F.turanDensity) ∧
      Tendsto (fun k => (G k).lagrangian) atTop (𝓝 F.turanDensity) := by
  classical
  have happrox (k : ℕ) : ∃ n : ℕ, ∃ G : RGraph r (Fin (n + 1)),
      ¬ Nonempty (Hom F G) ∧
        F.turanDensity - 1 / ((k : ℝ) + 1) < G.lagrangian ∧
        G.lagrangian ≤ F.turanDensity := by
    apply exists_nonempty_homAvoiding_lagrangian_gt hF
    exact sub_lt_self _ (by positivity)
  choose n G hno hlo hhi using happrox
  refine ⟨n, G, hno, hhi, ?_⟩
  have hlow : Tendsto (fun k : ℕ => F.turanDensity - 1 / ((k : ℝ) + 1))
      atTop (𝓝 F.turanDensity) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := F.turanDensity)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact hlow.squeeze' tendsto_const_nhds
    (Eventually.of_forall (fun k => (hlo k).le)) (Eventually.of_forall hhi)

/-- To prove the transfer lower bound it suffices to bound the polynomial
maximum for every nonempty avoiding template and every finite complete
second factor. The second uniformity is independent in this analytic lemma. -/
theorem theta_turanDensity_one_le_of_complete_bounds (hF : F.edges.Nonempty)
    (d : ℕ) {L : ℝ}
    (hbound : ∀ (n : ℕ) (G : RGraph r (Fin (n + 1))),
      ¬ Nonempty (Hom F G) → ∀ m : ℕ,
        theta r G.lagrangian (RGraph.complete : RGraph d (Fin (m + 1))).lagrangian ≤ L) :
    theta r F.turanDensity 1 ≤ L := by
  obtain ⟨n, G, hno, _, hlim⟩ := exists_nonempty_homAvoiding_lagrangian_sequence hF
  apply le_of_tendsto (tendsto_theta_of_tendsto r hlim (tendsto_lagrangian_complete d))
  exact Eventually.of_forall (fun k => hbound (n k) (G k) (hno k) k)

theorem upsilon_turanDensity_le_of_complete_bounds (hr : 2 ≤ r)
    (hF : F.edges.Nonempty) (d : ℕ) {L : ℝ}
    (hbound : ∀ (n : ℕ) (G : RGraph r (Fin (n + 1))),
      ¬ Nonempty (Hom F G) → ∀ m : ℕ,
        theta r G.lagrangian (RGraph.complete : RGraph d (Fin (m + 1))).lagrangian ≤ L) :
    upsilon r F.turanDensity ≤ L := by
  rw [← theta_unit_eq_upsilon hr ⟨F.turanDensity_nonneg, F.turanDensity_le_one⟩]
  exact theta_turanDensity_one_le_of_complete_bounds hF d hbound

end SingleTuran
