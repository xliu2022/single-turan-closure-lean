/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.OrderedEdges
public import SingleTuran.ThetaConstruction

/-! # A finite tree construction for the ordinary transfer

There is one root copy of `F`, one child copy of `F` for every root vertex,
and an edge joining each parent to each vertex in its child copy.  The
remaining vertices of each joining edge are private to that particular
parent--child pair.  All statements below concern ordinary hypergraph
homomorphisms, which may identify vertices belonging to different edges.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

abbrev OrdinaryTreeVertex (s : ℕ) (W : Type*) :=
  W ⊕ ((W × W) ⊕ ((W × W) × Fin s))

def ordinaryRoot {s : ℕ} {W : Type*} (v : W) : OrdinaryTreeVertex s W :=
  Sum.inl v

def ordinaryChild {s : ℕ} {W : Type*} (v w : W) : OrdinaryTreeVertex s W :=
  Sum.inr (Sum.inl (v, w))

def ordinaryAux {s : ℕ} {W : Type*} (v w : W) (i : Fin s) :
    OrdinaryTreeVertex s W := Sum.inr (Sum.inr ((v, w), i))

theorem ordinaryRoot_injective {s : ℕ} {W : Type*} :
    Function.Injective (@ordinaryRoot s W) := Sum.inl_injective

theorem ordinaryChild_injective {s : ℕ} {W : Type*} (v : W) :
    Function.Injective (@ordinaryChild s W v) := by
  intro w z h
  simpa [ordinaryChild] using h

def ordinaryConnectorVertex {s : ℕ} {W : Type*} (v w : W) :
    Fin (s + 2) → OrdinaryTreeVertex s W :=
  Fin.cases (ordinaryRoot v) (Fin.cases (ordinaryChild v w) (ordinaryAux v w))

@[simp] theorem ordinaryConnectorVertex_zero {s : ℕ} {W : Type*} (v w : W) :
    ordinaryConnectorVertex (s := s) v w 0 = ordinaryRoot v := rfl

@[simp] theorem ordinaryConnectorVertex_one {s : ℕ} {W : Type*} (v w : W) :
    ordinaryConnectorVertex (s := s) v w 1 = ordinaryChild v w := rfl

@[simp] theorem ordinaryConnectorVertex_succ_succ {s : ℕ} {W : Type*}
    (v w : W) (i : Fin s) :
    ordinaryConnectorVertex v w i.succ.succ = ordinaryAux v w i := rfl

theorem ordinaryConnectorVertex_injective {s : ℕ} {W : Type*} (v w : W) :
    Function.Injective (ordinaryConnectorVertex (s := s) v w) := by
  let code : OrdinaryTreeVertex s W → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun p => p.2.val + 2))
  have hcode (k : Fin (s + 2)) : code (ordinaryConnectorVertex v w k) = k.val := by
    refine Fin.cases ?_ (fun k => ?_) k
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) k <;> rfl
  intro i j h
  apply Fin.ext
  rw [← hcode i, ← hcode j, h]

def ordinaryConnector {s : ℕ} {W : Type*} [DecidableEq W] (v w : W) :
    Finset (OrdinaryTreeVertex s W) :=
  Finset.univ.image (ordinaryConnectorVertex v w)

@[simp] theorem card_ordinaryConnector {s : ℕ} {W : Type*} [DecidableEq W]
    (v w : W) : (ordinaryConnector (s := s) v w).card = s + 2 := by
  rw [ordinaryConnector, Finset.card_image_of_injective _
    (ordinaryConnectorVertex_injective v w), Finset.card_univ, Fintype.card_fin]

theorem ordinaryRoot_mem_connector {s : ℕ} {W : Type*} [DecidableEq W]
    (v w : W) : ordinaryRoot v ∈ ordinaryConnector (s := s) v w := by
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

theorem ordinaryChild_mem_connector {s : ℕ} {W : Type*} [DecidableEq W]
    (v w : W) : ordinaryChild v w ∈ ordinaryConnector (s := s) v w := by
  exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

section Construction

variable {s : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

def ordinaryTree (F : RGraph (s + 2) W) : RGraph (s + 2) (OrdinaryTreeVertex s W) where
  edges := (F.edges.image (fun e => e.image ordinaryRoot)) ∪
    ((Finset.univ.biUnion fun v => F.edges.image (fun e => e.image (ordinaryChild v))) ∪
      (Finset.univ.image fun p : W × W => ordinaryConnector p.1 p.2))
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.card_image_of_injective _ ordinaryRoot_injective, F.uniform a ha]
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨v, _, he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        rw [Finset.card_image_of_injective _ (ordinaryChild_injective v), F.uniform a ha]
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        exact card_ordinaryConnector p.1 p.2

theorem ordinaryTree_root_edge (F : RGraph (s + 2) W) {e : Finset W}
    (he : e ∈ F.edges) : e.image ordinaryRoot ∈ (ordinaryTree F).edges := by
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)

theorem ordinaryTree_child_edge (F : RGraph (s + 2) W) (v : W) {e : Finset W}
    (he : e ∈ F.edges) : e.image (ordinaryChild v) ∈ (ordinaryTree F).edges := by
  exact Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩))

theorem ordinaryTree_connector_edge (F : RGraph (s + 2) W) (v w : W) :
    ordinaryConnector v w ∈ (ordinaryTree F).edges := by
  exact Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(v, w), Finset.mem_univ _, rfl⟩))

def ordinaryTree_rootHom (F : RGraph (s + 2) W) : Hom F (ordinaryTree F) where
  toFun := ordinaryRoot
  map_edge := by intro e he; exact ordinaryTree_root_edge F he

def ordinaryTree_childHom (F : RGraph (s + 2) W) (v : W) : Hom F (ordinaryTree F) where
  toFun := ordinaryChild v
  map_edge := by intro e he; exact ordinaryTree_child_edge F v he

theorem ordinaryTree_edges_nonempty {F : RGraph (s + 2) W} (hF : F.edges.Nonempty) :
    (ordinaryTree F).edges.Nonempty := by
  obtain ⟨e, he⟩ := hF
  exact ⟨_, ordinaryTree_root_edge F he⟩

/-- Pair coverage is sufficient to fill the private joining edges. -/
theorem ordinaryTree_hom_of_avoiding_parent
    {V : Type*} [DecidableEq V] {F : RGraph (s + 2) W} {H : RGraph (s + 2) V}
    (hH : H.TwoCovered) (f : Hom F H) (g : W → Hom F H)
    (hne : ∀ v w, f v ≠ g v w) : Nonempty (Hom (ordinaryTree F) H) := by
  classical
  choose a ha hedge hzero hone using
    fun v w => exists_enumeration_pair (by omega : 2 ≤ s + 2) hH (hne v w)
  let ψ : OrdinaryTreeVertex s W → V :=
    Sum.elim f (Sum.elim (fun p => g p.1 p.2) (fun p => a p.1.1 p.1.2 p.2.succ.succ))
  have hroot (v : W) : ψ (ordinaryRoot v) = f v := rfl
  have hchild (v w : W) : ψ (ordinaryChild v w) = g v w := rfl
  have hconnector (v w : W) (k : Fin (s + 2)) :
      ψ (ordinaryConnectorVertex v w k) = a v w k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact (hzero v w).symm
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact (hone v w).symm
      · rfl
  refine ⟨⟨ψ, ?_⟩⟩
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    simpa only [Finset.image_image, Function.comp_def, hroot] using f.map_mem hb
  · rcases Finset.mem_union.mp he with he | he
    · obtain ⟨v, _, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      simpa only [Finset.image_image, Function.comp_def, hchild] using (g v).map_mem hb
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      simpa only [ordinaryConnector, Finset.image_image, Function.comp_def, hconnector]
        using hedge p.1 p.2

end Construction

end SingleTuran
