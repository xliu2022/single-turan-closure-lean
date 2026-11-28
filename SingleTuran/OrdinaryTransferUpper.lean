/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.OrdinaryTreeHom
public import SingleTuran.OrdinaryTransferDeletion
public import SingleSpectrum.Turan.DensityBridge

/-! # The upper bound for the ordinary tree transfer

Above the transfer threshold, every single-vertex deletion still has
Lagrangian exceeding the original forbidden density.  Thus it receives a
homomorphism from `F`.  On a minimal optimal support, pair coverage fills
the private connector edges and realizes the whole tree construction.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph

variable {s : ℕ} {W V : Type*} [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V]

theorem ordinaryTree_hom_of_twoCovered_lagrangian_gt
    (F : RGraph (s + 2) W) (H : RGraph (s + 2) V)
    (hH : H.TwoCovered)
    (hlarge : upsilon (s + 2) F.turanDensity < H.lagrangian) :
    Nonempty (Hom (ordinaryTree F) H) := by
  classical
  have hr : 2 ≤ s + 2 := by omega
  have hb : F.turanDensity ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨F.turanDensity_nonneg, F.turanDensity_le_one⟩
  have hFlarge : F.turanDensity < H.lagrangian := (le_upsilon hr hb).trans_lt hlarge
  have hpos : 0 < H.lagrangian := F.turanDensity_nonneg.trans_lt hFlarge
  obtain ⟨e, he⟩ := H.edges_nonempty_of_lagrangian_pos hpos
  have hcard : 1 < Fintype.card V := by
    have hle := Finset.card_le_univ e
    rw [H.uniform e he] at hle
    omega
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hretained (v : V) : (Finset.univ.erase v).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩⟩
  have hroot : Nonempty (Hom F H) := by
    by_contra hno
    exact (not_le_of_gt hFlarge) (lagrangian_le_turanDensity_of_noHom hno)
  obtain ⟨f⟩ := hroot
  have hchild (v : W) : Nonempty (Hom F (H.restrict (Finset.univ.erase (f v)))) := by
    by_contra hno
    have hgt := vertex_deletion_lagrangian_gt H (f v) hr hb (hretained (f v)) hlarge
    exact (not_le_of_gt hgt) (lagrangian_le_turanDensity_of_noHom hno)
  let g (v : W) : Hom F (H.restrict (Finset.univ.erase (f v))) :=
    Classical.choice (hchild v)
  apply ordinaryTree_hom_of_avoiding_parent hH f
    (fun v => (H.restrictEmbedding (Finset.univ.erase (f v))).toHom.comp (g v))
  intro v w h
  have hn : (g v w).val ≠ f v := (Finset.mem_erase.mp (g v w).property).1
  exact hn h.symm

/-- Every finite homomorphism-avoiding target satisfies the transfer bound.
The reduction to a two-covered target is supplied by an actual optimal
support restriction, not imposed on the arbitrary target. -/
theorem lagrangian_le_upsilon_of_noHom_ordinaryTree
    (F : RGraph (s + 2) W) (H : RGraph (s + 2) V)
    (hno : ¬ Nonempty (Hom (ordinaryTree F) H)) :
    H.lagrangian ≤ upsilon (s + 2) F.turanDensity := by
  classical
  have hb : F.turanDensity ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨F.turanDensity_nonneg, F.turanDensity_le_one⟩
  cases isEmpty_or_nonempty V
  · rw [lagrangian_of_isEmpty]
    exact F.turanDensity_nonneg.trans (le_upsilon (by omega) hb)
  · obtain ⟨x, hx⟩ := H.exists_minimal_optimal
    by_contra hbound
    have hlarge : upsilon (s + 2) F.turanDensity <
        (H.restrict (weightSupport x)).lagrangian := by
      rw [hx.restrict_lagrangian]
      exact lt_of_not_ge hbound
    obtain ⟨f⟩ := ordinaryTree_hom_of_twoCovered_lagrangian_gt F
      (H.restrict (weightSupport x)) hx.restrict_twoCovered hlarge
    exact hno ⟨(H.restrictEmbedding (weightSupport x)).toHom.comp f⟩

/-- The ordinary injective-copy Turán density of the explicit finite tree
is at most the transfer value. -/
theorem ordinaryTree_turanDensity_le_upsilon
    (F : RGraph (s + 2) W) (hF : F.edges.Nonempty) :
    (ordinaryTree F).turanDensity ≤ upsilon (s + 2) F.turanDensity := by
  rw [turanDensity_eq_homAvoidingLagrangianSup (ordinaryTree_edges_nonempty hF)]
  apply csSup_le (homAvoidingLagrangianValues_nonempty (ordinaryTree_edges_nonempty hF))
  rintro a ⟨n, H, hH, rfl⟩
  exact lagrangian_le_upsilon_of_noHom_ordinaryTree F H hH

end SingleTuran
