/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.Basic
public import SingleSpectrum.Turan.AsymptoticNormalization
public import SingleSpectrum.Lagrangian.Sampling

/-!
# The Lagrangian lower bound for ordinary Turán density

This is the lower-bound direction of Lemma 2.1.  It is derived from finite
weighted sampling and the actual injective-copy extremal numbers.  No
blow-up invariance or supersaturation result is assumed.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- Every weighting of a homomorphism-avoiding target gives a genuine lower
bound on every finite normalized extremal number. -/
theorem polynomial_le_extremalDensity_of_noHom {F : RGraph r W} {T : RGraph r V}
    (hF : ¬ Nonempty (Hom F T)) {x : V → ℝ} (hx : x ∈ probabilitySimplex V)
    {n : ℕ} (hn : r ≤ n) : T.polynomial x ≤ extremalDensity F n := by
  have hb (f : Fin n → V) : ((T.samplePullback f).edges.card : ℝ) ≤ extremalNumber F n := by
    exact_mod_cast card_le_extremalNumber (free_of_hom_target hF (T.sampleHom f))
  simpa only [Fintype.card_fin, extremalDensity] using
    T.polynomial_le_of_sample_edge_bound (I := Fin n) hx (by simpa using hn) hb

theorem polynomial_le_turanDensity_of_noHom {F : RGraph r W} {T : RGraph r V}
    (hF : ¬ Nonempty (Hom F T)) {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    T.polynomial x ≤ turanDensity F := by
  apply le_turanDensity
  intro n hn
  exact polynomial_le_extremalDensity_of_noHom hF hx hn

/-- The lower-bound direction of the ordinary density--Lagrangian identity. -/
theorem lagrangian_le_turanDensity_of_noHom {F : RGraph r W} {T : RGraph r V}
    (hF : ¬ Nonempty (Hom F T)) : T.lagrangian ≤ turanDensity F := by
  cases isEmpty_or_nonempty V
  · simpa only [lagrangian_of_isEmpty] using turanDensity_nonneg F
  · exact T.lagrangian_le fun _ hx => polynomial_le_turanDensity_of_noHom hF hx

/-- Lagrangian values of all finite targets avoiding `F` as a homomorphism.
This is distinct from the definition of ordinary Turán density. -/
def homAvoidingLagrangianValues (F : RGraph r W) : Set ℝ :=
  {x | ∃ n : ℕ, ∃ T : RGraph r (Fin n), ¬ Nonempty (Hom F T) ∧ T.lagrangian = x}

noncomputable def homAvoidingLagrangianSup (F : RGraph r W) : ℝ :=
  sSup (homAvoidingLagrangianValues F)

theorem homAvoidingLagrangianValues_nonempty {F : RGraph r W} (hF : F.edges.Nonempty) :
    (homAvoidingLagrangianValues F).Nonempty := by
  refine ⟨0, 0, empty, ?_, lagrangian_empty⟩
  rintro ⟨f⟩
  obtain ⟨e, he⟩ := hF
  have h := f.map_edge e he
  simp at h

theorem homAvoidingLagrangianValues_bddAbove (F : RGraph r W) :
    BddAbove (homAvoidingLagrangianValues F) := by
  refine ⟨1, ?_⟩
  rintro x ⟨n, T, _, rfl⟩
  exact T.lagrangian_le_one

theorem homAvoidingLagrangianSup_le_turanDensity {F : RGraph r W} (hF : F.edges.Nonempty) :
    homAvoidingLagrangianSup F ≤ turanDensity F := by
  apply csSup_le (homAvoidingLagrangianValues_nonempty hF)
  rintro x ⟨n, T, hFT, rfl⟩
  exact lagrangian_le_turanDensity_of_noHom hFT

/-- When the forbidden hypergraph is two-covered, every homomorphism from it
is injective, so the reverse inequality follows directly from actual extremal
graphs.  This special case requires no blow-up supersaturation theorem. -/
theorem turanDensity_le_homAvoidingLagrangianSup_of_twoCovered
    {F : RGraph r W} (hF : F.edges.Nonempty) (hcover : F.TwoCovered) :
    turanDensity F ≤ homAvoidingLagrangianSup F := by
  apply le_of_tendsto (tendsto_factorial_extremalNumber_div_pow hF)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨G, hG, hcard⟩ := exists_extremal hF n
  have hno : ¬ Nonempty (Hom F G) := by
    rintro ⟨f⟩
    exact hG ⟨f.toEmbedding hcover⟩
  have hsup : G.lagrangian ≤ homAvoidingLagrangianSup F :=
    le_csSup (homAvoidingLagrangianValues_bddAbove F) ⟨n, G, hno, rfl⟩
  have hlow := G.normalized_edge_count_le_lagrangian
  simp only [Fintype.card_fin, hcard] at hlow
  exact hlow.trans hsup

theorem turanDensity_eq_homAvoidingLagrangianSup_of_twoCovered
    {F : RGraph r W} (hF : F.edges.Nonempty) (hcover : F.TwoCovered) :
    turanDensity F = homAvoidingLagrangianSup F :=
  le_antisymm (turanDensity_le_homAvoidingLagrangianSup_of_twoCovered hF hcover)
    (homAvoidingLagrangianSup_le_turanDensity hF)

end SingleSpectrum.RGraph
