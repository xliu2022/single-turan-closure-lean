/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.OrdinaryTransferUpper
public import SingleTuran.OrdinaryTransferLower
public import SingleTuran.FinalTransfer

/-! # The ordinary transfer, proved by an explicit finite construction

This module discharges `OrdinaryTransfer` without an external theorem
assumption.  The proof independently constructs a root copy and child
copies of the forbidden graph, joined by edges whose auxiliary vertices
are private to each parent--child pair.  The upper bound uses vertex
deletion and minimal optimal supports.  The lower bound uses actual finite
one-apex targets and the proved ordinary density--Lagrangian identity.

No claim about access to, or reconstruction of, a particular unpublished
source is needed for the theorem below.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph

/-- The explicit finite tree realizes exactly the ordinary transfer. -/
theorem ordinaryTree_turanDensity_eq_upsilon {s : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (F : RGraph (s + 2) W)
    (hF : F.edges.Nonempty) :
    (ordinaryTree F).turanDensity = upsilon (s + 2) F.turanDensity :=
  le_antisymm (ordinaryTree_turanDensity_le_upsilon F hF)
    (upsilon_le_ordinaryTree_turanDensity F hF)

/-- Ordinary single-forbidden-hypergraph densities are closed under
`b ↦ ((r-1)/(r-b))^(r-1)`, for every uniformity required by the paper. -/
theorem ordinary_transfer : OrdinaryTransfer := by
  intro r hr b hb
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 2 := ⟨r - 2, by omega⟩
  obtain ⟨n, F, hF, rfl⟩ := hb
  have hmem := turanDensity_mem_singleTuranSpectrum (ordinaryTree_edges_nonempty hF)
  rwa [ordinaryTree_turanDensity_eq_upsilon F hF] at hmem

end SingleTuran
