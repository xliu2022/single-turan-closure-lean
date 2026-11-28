/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.OrdinaryTransferScalars
public import SingleTuran.OrdinaryTreeHom

/-! # The ordinary tree transfer lower bound

The actual one-apex target built from any homomorphism-avoiding template
and a complete graph avoids the actual finite tree. Its proved Lagrangian
identity and two finite-template limits give the transfer value as an
ordinary Turan-density lower bound.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph

variable {s : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

theorem upsilon_le_ordinaryTree_turanDensity
    (F : RGraph (s + 2) W) (hF : F.edges.Nonempty) :
    upsilon (s + 2) F.turanDensity ≤ (ordinaryTree F).turanDensity := by
  apply upsilon_turanDensity_le_of_complete_bounds (by omega) hF (s + 1)
  intro n G hFG m
  let C : RGraph (s + 1) (Fin (m + 1)) := RGraph.complete
  have hno : ¬ Nonempty (Hom (ordinaryTree F) (thetaGraph G C)) :=
    ordinaryTree_noHom_thetaGraph hFG
  have hbound := lagrangian_le_turanDensity_of_noHom hno
  rwa [lagrangian_thetaGraph G C (by omega)] at hbound

end SingleTuran
