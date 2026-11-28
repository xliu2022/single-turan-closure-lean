/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.DenseProduct
public import SingleSpectrum.Lagrangian.Sampling

/-! # Sampling upper bounds for the finite dense product -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r N : ℕ} {d : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every factor of `W_{N,r}(d)` has Lagrangian strictly above `d`. -/
theorem DenseGraph.lt_lagrangian (H : DenseGraph r N d) (hN : 0 < N) :
    d < H.val.lagrangian := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hpow : (0 : ℝ) < (N : ℝ) ^ r := pow_pos (by exact_mod_cast hN) _
  calc
    d < (r.factorial : ℝ) * H.val.edges.card / (N : ℝ) ^ r :=
      (lt_div_iff₀ hpow).mpr H.property
    _ ≤ H.val.lagrangian := by simpa using H.val.normalized_edge_count_le_lagrangian

omit [Fintype V] in
/-- If a sampled graph exceeded the edge threshold, it would be a factor and
would yield a homomorphism from the whole product. -/
theorem sample_bound_of_not_hom_denseProduct (H : RGraph r V)
    (h : ¬ Nonempty (Hom (denseProduct r N d) H)) :
    ∀ f : Fin N → V, (r.factorial : ℝ) * (H.samplePullback f).edges.card ≤ d * (N : ℝ) ^ r := by
  intro f
  apply le_of_not_gt
  intro hgt
  let G : DenseGraph r N d := ⟨H.samplePullback f, hgt⟩
  exact h ⟨(H.sampleHom f).comp (denseProductProjection G)⟩

/-- The exact upper bound on every homomorphism-free target, proved from the
finite sampling identity. -/
theorem lagrangian_le_of_not_hom_denseProduct (H : RGraph r V) (hd : 0 ≤ d) (hN : r ≤ N)
    (h : ¬ Nonempty (Hom (denseProduct r N d) H)) :
    H.lagrangian ≤ d * (N : ℝ) ^ r / (N.descFactorial r : ℝ) := by
  have hb := H.sample_bound_of_not_hom_denseProduct h
  simpa only [Fintype.card_fin] using
    H.lagrangian_le_of_normalized_sample_bound (I := Fin N) hd
      (by simpa only [Fintype.card_fin] using hN) (by simpa only [Fintype.card_fin] using hb)

end SingleSpectrum.RGraph
