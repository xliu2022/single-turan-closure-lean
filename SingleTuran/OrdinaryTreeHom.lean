/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.OrdinaryTreeConstruction

/-! # The tree construction avoids every one-apex transfer target

A copy of `F` avoiding the unique apex projects to the old target `G`.
If the root copy meets the apex instead, the child copy at that root vertex
avoids the apex, because every parent--child pair belongs to a joining edge.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph

section Projection

variable {r : ℕ} {W V U : Type*} [DecidableEq W]
  [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- A homomorphism which avoids the apex projects to the internal factor. -/
theorem thetaGraph_hom_of_avoiding_apex {F : RGraph (r + 1) W}
    {G : RGraph (r + 1) V} {C : RGraph r U}
    (φ : Hom F (thetaGraph G C)) (hφ : ∀ w, φ w ≠ none) :
    Nonempty (Hom F G) := by
  classical
  have hex (w : W) : ∃ p : V × U, φ w = some p := by
    cases h : φ w with
    | none => exact False.elim (hφ w h)
    | some p => exact ⟨p, rfl⟩
  choose p hp using hex
  refine ⟨⟨fun w => (p w).1, ?_⟩⟩
  intro e he
  have hedge := φ.map_mem he
  change e.image φ ∈ (liftSome (G.samplePullback Prod.fst)).edges ∪
    (addAnchor (C.samplePullback Prod.snd)).edges at hedge
  have hnone : none ∉ e.image φ := by
    intro hn
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hn
    exact hφ w hw
  rcases Finset.mem_union.mp hedge with hlift | hanchor
  · obtain ⟨a, ha, himage⟩ := mem_map.mp hlift
    change a.image some = e.image φ at himage
    have himage' : (e.image p).image some = a.image some := by
      rw [himage, Finset.image_image]
      apply Finset.image_congr
      intro w _
      exact (hp w).symm
    have hap : e.image p = a := Finset.image_injective (Option.some_injective _) himage'
    have hproj := (mem_samplePullback.mp ha).2
    rw [← hap, Finset.image_image] at hproj
    exact hproj
  · exact False.elim (hnone (anchor_mem_edge hanchor))

end Projection

section Tree

variable {s : ℕ} {W V U : Type*} [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

theorem ordinaryTree_noHom_thetaGraph {F : RGraph (s + 2) W}
    {G : RGraph (s + 2) V} {C : RGraph (s + 1) U}
    (hFG : ¬ Nonempty (Hom F G)) :
    ¬ Nonempty (Hom (ordinaryTree F) (thetaGraph G C)) := by
  classical
  rintro ⟨φ⟩
  by_cases hroot : ∀ v : W, φ (ordinaryRoot v) ≠ none
  · apply hFG
    apply thetaGraph_hom_of_avoiding_apex (φ.comp (ordinaryTree_rootHom F))
    exact hroot
  · push_neg at hroot
    obtain ⟨v, hv⟩ := hroot
    have hchild (w : W) : φ (ordinaryChild v w) ≠ none := by
      intro hw
      have heq := φ.injOn_edge (ordinaryTree_connector_edge F v w)
        (ordinaryRoot_mem_connector v w) (ordinaryChild_mem_connector v w)
        (hv.trans hw.symm)
      cases heq
    apply hFG
    apply thetaGraph_hom_of_avoiding_apex (φ.comp (ordinaryTree_childHom F v))
    exact hchild

end Tree

end SingleTuran
