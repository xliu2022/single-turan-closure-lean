/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.FunLike.Basic
public import SingleSpectrum.CommonTactics

/-! # Finite uniform hypergraphs and their homomorphisms

Edges are finite sets, so a homomorphism must preserve the cardinality of each edge.
In particular, it is injective on each edge, although not necessarily on the vertex set.
-/

@[expose] public section

namespace SingleSpectrum

/-- A finite simple `r`-uniform hypergraph on the vertex type `V`. -/
structure RGraph (r : ℕ) (V : Type*) [DecidableEq V] where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = r

namespace RGraph

variable {r : ℕ} {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]

@[ext] theorem ext {H K : RGraph r V} (h : H.edges = K.edges) : H = K := by
  cases H
  cases K
  cases h
  rfl

instance : DecidableEq (RGraph r V) := fun H K =>
  if h : H.edges = K.edges then isTrue (ext h)
  else isFalse (fun h' => h (congrArg RGraph.edges h'))

noncomputable instance [Fintype V] : Fintype (RGraph r V) :=
  Fintype.ofInjective RGraph.edges (fun _ _ h => ext h)

/-- The edgeless hypergraph, including its specified ambient vertex type. -/
def empty : RGraph r V := ⟨∅, by simp⟩

@[simp] theorem empty_edges : (empty : RGraph r V).edges = ∅ := rfl

/-- The complete uniform hypergraph on a finite vertex type. -/
def complete [Fintype V] : RGraph r V where
  edges := Finset.univ.powersetCard r
  uniform := by intro e he; exact (Finset.mem_powersetCard.mp he).2

@[simp] theorem mem_complete [Fintype V] {e : Finset V} :
    e ∈ (complete : RGraph r V).edges ↔ e.card = r := by simp [complete]

@[simp] theorem card_complete_edges [Fintype V] :
    (complete : RGraph r V).edges.card = (Fintype.card V).choose r := by simp [complete]

theorem edges_subset_complete [Fintype V] (H : RGraph r V) :
    H.edges ⊆ (complete : RGraph r V).edges := fun e he => mem_complete.mpr (H.uniform e he)

/-- A hypergraph homomorphism sends each edge onto an edge. -/
structure Hom (H : RGraph r V) (K : RGraph r W) where
  toFun : V → W
  map_edge : ∀ e ∈ H.edges, e.image toFun ∈ K.edges

instance {H : RGraph r V} {K : RGraph r W} : FunLike (Hom H K) V W where
  coe := Hom.toFun
  coe_injective := by
    intro f g h
    cases f
    cases g
    cases h
    rfl

namespace Hom

variable {H : RGraph r V} {K : RGraph r W} {L : RGraph r U}

theorem map_mem (f : Hom H K) {e : Finset V} (he : e ∈ H.edges) :
    e.image f ∈ K.edges := f.map_edge e he

@[ext] theorem ext {f g : Hom H K} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h

/-- The identity homomorphism. -/
def id (H : RGraph r V) : Hom H H where
  toFun := fun v => v
  map_edge := by intro e he; simpa using he

@[simp] theorem id_apply (H : RGraph r V) (v : V) : id H v = v := rfl

/-- Composition of homomorphisms. -/
def comp (g : Hom K L) (f : Hom H K) : Hom H L where
  toFun := g ∘ f
  map_edge := by
    intro e he
    change e.image (g.toFun ∘ f.toFun) ∈ L.edges
    rw [← Finset.image_image]
    exact g.map_edge _ (f.map_edge e he)

@[simp] theorem comp_apply (g : Hom K L) (f : Hom H K) (v : V) :
    g.comp f v = g (f v) := rfl

@[simp] theorem id_comp (f : Hom H K) : (id K).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : Hom H K) : f.comp (id H) = f := by ext; rfl

/-- Uniformity forces a homomorphism to be injective on every edge. -/
theorem injOn_edge (f : Hom H K) {e : Finset V} (he : e ∈ H.edges) :
    Set.InjOn f (e : Set V) := by
  apply Finset.card_image_iff.mp
  change (e.image f.toFun).card = e.card
  rw [K.uniform _ (f.map_edge e he), H.uniform e he]

end Hom

/-- Every pair of distinct vertices belongs to an edge. -/
def TwoCovered (H : RGraph r V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e

def NoIsolatedVertices (H : RGraph r V) : Prop :=
  ∀ v, ∃ e ∈ H.edges, v ∈ e

theorem TwoCovered.noIsolatedVertices [Nontrivial V] {H : RGraph r V} (hH : H.TwoCovered) :
    H.NoIsolatedVertices := by
  intro v
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨e, he, hv, _⟩ := hH huv.symm
  exact ⟨e, he, hv⟩

/-- A homomorphism out of a two-covered hypergraph is globally injective. -/
theorem TwoCovered.injective {H : RGraph r V} {K : RGraph r W}
    (hH : H.TwoCovered) (f : Hom H K) : Function.Injective f := by
  intro u v huv
  by_contra hne
  obtain ⟨e, he, hu, hv⟩ := hH hne
  exact hne (f.injOn_edge he hu hv huv)

/-- An embedding is an injective homomorphism; it need not reflect nonedges. -/
structure Embedding (H : RGraph r V) (K : RGraph r W) extends Hom H K where
  injective : Function.Injective toFun

instance {H : RGraph r V} {K : RGraph r W} : CoeFun (Embedding H K) (fun _ => V → W) :=
  ⟨fun f => f.toHom⟩

/-- Turn a homomorphism from a two-covered hypergraph into an embedding. -/
def Hom.toEmbedding {H : RGraph r V} {K : RGraph r W}
    (f : Hom H K) (hH : H.TwoCovered) : Embedding H K :=
  { f with injective := hH.injective f }

/-- A vertex map induced by an inclusion of edge sets. -/
def inclusion {H K : RGraph r V} (h : H.edges ⊆ K.edges) : Hom H K where
  toFun := fun v => v
  map_edge := by intro e he; simpa using h he

/-- Induce on a vertex subset, retaining the ambient type and therefore isolated vertices. -/
def induce (H : RGraph r V) (s : Finset V) : RGraph r V where
  edges := H.edges.filter (fun e => e ⊆ s)
  uniform := by intro e he; exact H.uniform e (Finset.mem_filter.mp he).1

@[simp] theorem mem_induce {H : RGraph r V} {s e : Finset V} :
    e ∈ (H.induce s).edges ↔ e ∈ H.edges ∧ e ⊆ s := Finset.mem_filter

def induceHom (H : RGraph r V) (s : Finset V) : Hom (H.induce s) H :=
  inclusion (by intro e he; exact (Finset.mem_filter.mp he).1)

/-- Relabel a hypergraph by an injective vertex map. -/
def map (H : RGraph r V) (f : V ↪ W) : RGraph r W where
  edges := H.edges.image (fun e => e.image f)
  uniform := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ f.injective, H.uniform a ha]

@[simp] theorem mem_map {H : RGraph r V} {f : V ↪ W} {e : Finset W} :
    e ∈ (H.map f).edges ↔ ∃ a ∈ H.edges, a.image f = e := Finset.mem_image

def mapEmbedding (H : RGraph r V) (f : V ↪ W) : Embedding H (H.map f) where
  toFun := f
  map_edge := by intro e he; exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  injective := f.injective

/-- Restrict the vertex type itself to `s`, discarding vertices outside `s`. -/
def restrict (H : RGraph r V) (s : Finset V) : RGraph r s where
  edges := Finset.univ.powerset.filter (fun e => e.image Subtype.val ∈ H.edges)
  uniform := by
    intro e he
    have h := H.uniform _ (Finset.mem_filter.mp he).2
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h

@[simp] theorem mem_restrict {H : RGraph r V} {s : Finset V} {e : Finset s} :
    e ∈ (H.restrict s).edges ↔ e.image Subtype.val ∈ H.edges := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ e), h⟩

def restrictEmbedding (H : RGraph r V) (s : Finset V) : Embedding (H.restrict s) H where
  toFun := Subtype.val
  map_edge := by intro e he; exact mem_restrict.mp he
  injective := Subtype.val_injective

/-- Retaining isolated vertices or discarding them gives homomorphic graphs,
provided the retained vertex set is nonempty. -/
noncomputable def induceToRestrict (H : RGraph r V) (s : Finset V) (hs : s.Nonempty) :
    Hom (H.induce s) (H.restrict s) := by
  classical
  let a : s := ⟨hs.choose, hs.choose_spec⟩
  let f : V → s := fun v => if h : v ∈ s then ⟨v, h⟩ else a
  refine ⟨f, ?_⟩
  intro e he
  apply mem_restrict.mpr
  rw [Finset.image_image]
  have himage : e.image (Subtype.val ∘ f) = e := by
    calc
      e.image (Subtype.val ∘ f) = e.image id := by
        apply Finset.image_congr
        intro v hv
        simp [f, (mem_induce.mp he).2 hv]
      _ = e := Finset.image_id
  rw [himage]
  exact (mem_induce.mp he).1

def restrictToInduce (H : RGraph r V) (s : Finset V) : Hom (H.restrict s) (H.induce s) where
  toFun := Subtype.val
  map_edge := by
    intro e he
    refine mem_induce.mpr ⟨mem_restrict.mp he, ?_⟩
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    exact u.property

/-- Restriction to a smaller vertex set preserves the edge bound `r`. -/
theorem card_le_of_edge {H : RGraph r V} {s : Finset V} (h : (H.restrict s).edges.Nonempty) :
    r ≤ s.card := by
  obtain ⟨e, he⟩ := h
  calc
    r = e.card := ((H.restrict s).uniform e he).symm
    _ ≤ Fintype.card s := Finset.card_le_univ e
    _ = s.card := Fintype.card_coe s

/-- The link at a vertex, retaining the original ambient type. -/
def linkAt (H : RGraph (r + 1) V) (v : V) : RGraph r V where
  edges := (H.edges.filter (fun e => v ∈ e)).image (fun e => e.erase v)
  uniform := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
      H.uniform e (Finset.mem_filter.mp he).1]
    omega

theorem linkAt_not_mem (H : RGraph (r + 1) V) (v : V) {e : Finset V}
    (he : e ∈ (H.linkAt v).edges) : v ∉ e := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  exact Finset.notMem_erase _ _

theorem erase_injOn_containing (v : V) :
    Set.InjOn (fun e : Finset V => e.erase v) {e | v ∈ e} := by
  intro e he e' he' h
  simpa [Finset.insert_erase he, Finset.insert_erase he'] using congrArg (insert v) h

section Pullback

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The pullback on finitely many positions. Repetitions in the vertex map are
allowed, but each edge must still have `r` distinct images. -/
def samplePullback (H : RGraph r V) (f : I → V) : RGraph r I where
  edges := Finset.univ.powersetCard r |>.filter (fun e => e.image f ∈ H.edges)
  uniform := by intro e he; exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

@[simp] theorem mem_samplePullback {H : RGraph r V} {f : I → V} {e : Finset I} :
    e ∈ (H.samplePullback f).edges ↔ e.card = r ∧ e.image f ∈ H.edges := by
  simp [samplePullback]

def sampleHom (H : RGraph r V) (f : I → V) : Hom (H.samplePullback f) H where
  toFun := f
  map_edge := by intro e he; exact (mem_samplePullback.mp he).2

end Pullback

end RGraph
end SingleSpectrum
