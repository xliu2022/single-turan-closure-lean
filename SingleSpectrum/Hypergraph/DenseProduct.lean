/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Product
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-! # The finite product `W_{N,r}(d)`

This is the actual product of all labeled `N`-vertex graphs whose normalized
edge count exceeds the parameter. No size bound or universal property is assumed.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

/-- The factor index set used in `W_{N,r}(d)`. -/
def DenseGraph (r N : ℕ) (d : ℝ) :=
  {H : RGraph r (Fin N) // d * (N : ℝ) ^ r < (r.factorial : ℝ) * H.edges.card}

noncomputable instance (r N : ℕ) (d : ℝ) : Fintype (DenseGraph r N d) :=
  Fintype.ofInjective (fun H : DenseGraph r N d => H.val) (fun _ _ h => Subtype.ext h)

instance (r N : ℕ) (d : ℝ) : DecidableEq (DenseGraph r N d) :=
  inferInstanceAs (DecidableEq {H : RGraph r (Fin N) //
    d * (N : ℝ) ^ r < (r.factorial : ℝ) * H.edges.card})

/-- The product `W_{N,r}(d)` in Lemma 2.2. -/
noncomputable def denseProduct (r N : ℕ) (d : ℝ) :
    RGraph r (DenseGraph r N d → Fin N) :=
  pi (V := fun _ : DenseGraph r N d => Fin N) (fun H : DenseGraph r N d => H.val)

noncomputable def denseProductProjection {r N : ℕ} {d : ℝ} (H : DenseGraph r N d) :
    Hom (denseProduct r N d) H.val where
  toFun := fun f => f H
  map_edge := by
    intro e he
    exact (mem_pi (G := fun G : DenseGraph r N d => G.val) |>.mp he).2 H

theorem denseGraph_nonempty {r N : ℕ} {d : ℝ}
    (hN : d * (N : ℝ) ^ r < (N.descFactorial r : ℝ)) : Nonempty (DenseGraph r N d) := by
  refine ⟨⟨complete, ?_⟩⟩
  simpa only [card_complete_edges, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] using hN

theorem DenseGraph.edges_nonempty {r N : ℕ} {d : ℝ} (H : DenseGraph r N d)
    (hd : 0 ≤ d) : H.val.edges.Nonempty := by
  by_contra h
  have he : H.val.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hh := H.property
  have h0 : 0 ≤ d * (N : ℝ) ^ r := mul_nonneg hd (pow_nonneg (Nat.cast_nonneg _) _)
  simp [he] at hh
  linarith

/-- The hypotheses in Lemma 2.2 guarantee that the finite product has an edge. -/
theorem denseProduct_edges_nonempty {r N : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hN : d * (N : ℝ) ^ r < (N.descFactorial r : ℝ)) :
    (denseProduct r N d).edges.Nonempty := by
  let : Nonempty (DenseGraph r N d) := denseGraph_nonempty hN
  exact pi_edges_nonempty (fun H : DenseGraph r N d => H.val) (fun H => H.edges_nonempty hd)

end SingleSpectrum.RGraph
