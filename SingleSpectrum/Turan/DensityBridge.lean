/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.HomSampling
public import SingleSpectrum.Turan.Classes

/-! # The ordinary Turán-density / homomorphism-free Lagrangian identity

The lower direction was proved by finite weighted sampling. The reverse
direction follows from the finite complete-box inequality and collision
bound: fixed-size samples of increasingly large ordinary forbidden-free
hosts are asymptotically homomorphism-free. A second limit in the sample
size removes its falling-factorial normalization.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open Filter
open scoped Topology

variable {r : ℕ} {V W : Type*} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

theorem normalized_turanDensity_le_homAvoidingLagrangianSup
    {F : RGraph r V} (hF : F.edges.Nonempty) {m : ℕ} (hm : 0 < m) :
    (m.descFactorial r : ℝ) / (m : ℝ) ^ r * F.turanDensity ≤
      homAvoidingLagrangianSup F := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlim := (tendsto_factorial_extremalNumber_div_pow hF).const_mul
    ((m.descFactorial r : ℝ) / (m : ℝ) ^ r)
  apply le_of_tendsto hlim
  filter_upwards [eventually_badSampleProbability_lt F m hε,
    eventually_ge_atTop 1] with n hn hnpos
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨G, hG, hcard⟩ := exists_extremal hF n
  have hbound := normalized_host_density_le_sup_add_bad hF G hm
  rw [G.polynomial_uniformWeight, Fintype.card_fin, hcard] at hbound
  exact hbound.trans (add_le_add le_rfl (hn G hG).le)

/-- The reverse direction of Lemma 2.1 for every finite forbidden
hypergraph, without a two-coverage assumption. -/
theorem turanDensity_le_homAvoidingLagrangianSup
    {F : RGraph r V} (hF : F.edges.Nonempty) :
    F.turanDensity ≤ homAvoidingLagrangianSup F := by
  have hnorm : Tendsto (fun m : ℕ => (m.descFactorial r : ℝ) / (m : ℝ) ^ r)
      atTop (𝓝 1) := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] using
      tendsto_factorial_choose_div_pow r
  have hlim : Tendsto (fun m : ℕ =>
      (m.descFactorial r : ℝ) / (m : ℝ) ^ r * F.turanDensity)
      atTop (𝓝 F.turanDensity) := by simpa only [one_mul] using hnorm.mul_const F.turanDensity
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact normalized_turanDensity_le_homAvoidingLagrangianSup hF (by omega)

/-- Lemma 2.1 for the actual injective-copy extremal density. -/
theorem turanDensity_eq_homAvoidingLagrangianSup
    {F : RGraph r V} (hF : F.edges.Nonempty) :
    F.turanDensity = homAvoidingLagrangianSup F :=
  le_antisymm (turanDensity_le_homAvoidingLagrangianSup hF)
    (homAvoidingLagrangianSup_le_turanDensity hF)

/-- Ordinary Turán density is monotone under a finite hypergraph
homomorphism. This consequence uses the now-proved general density identity. -/
theorem Hom.turanDensity_le {F : RGraph r V} {H : RGraph r W}
    (f : Hom F H) (hF : F.edges.Nonempty) : F.turanDensity ≤ H.turanDensity := by
  have hH : H.edges.Nonempty := by
    obtain ⟨e, he⟩ := hF
    exact ⟨e.image f, f.map_mem he⟩
  rw [turanDensity_eq_homAvoidingLagrangianSup hF,
    turanDensity_eq_homAvoidingLagrangianSup hH]
  apply csSup_le (homAvoidingLagrangianValues_nonempty hF)
  rintro a ⟨n, T, hT, rfl⟩
  apply le_csSup (homAvoidingLagrangianValues_bddAbove H)
  refine ⟨n, T, ?_, rfl⟩
  rintro ⟨g⟩
  exact hT ⟨g.comp f⟩

/-- Replacing each vertex by any fixed positive number of independent
copies preserves the ordinary Turán density. -/
theorem turanDensity_blowUp {F : RGraph r V} (hF : F.edges.Nonempty)
    {s : ℕ} (hs : 0 < s) : (F.blowUp s).turanDensity = F.turanDensity := by
  let i : Fin s := ⟨0, hs⟩
  have hB : (F.blowUp s).edges.Nonempty := by
    obtain ⟨e, he⟩ := hF
    exact ⟨e.image (F.blowUpEmbedding i), (F.blowUpEmbedding i).toHom.map_mem he⟩
  exact le_antisymm ((F.blowUpProjection s).turanDensity_le hB)
    (turanDensity_mono_forbidden (F.blowUpEmbedding i))

end SingleSpectrum.RGraph

namespace SingleSpectrum

/-- A proved instance of the dependency interface used by the product
criterion, valid in every uniformity. -/
theorem densityLagrangianBridge (r : ℕ) : DensityLagrangianBridge r := by
  intro V _ _ F hF
  exact RGraph.turanDensity_eq_homAvoidingLagrangianSup hF

end SingleSpectrum
