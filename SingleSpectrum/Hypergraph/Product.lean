/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

/-! # Categorical products of uniform hypergraphs

All product homomorphism theorems require a nonempty index type. This is the case
needed by the paper, whose products have at least one factor.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The finite categorical product: an `r`-set is an edge precisely when all its
coordinate projections are edges. -/
def pi (G : ∀ i, RGraph r (V i)) : RGraph r (∀ i, V i) where
  edges := Finset.univ.powerset.filter fun e =>
    e.card = r ∧ ∀ i, e.image (fun x => x i) ∈ (G i).edges
  uniform := by intro e he; exact (Finset.mem_filter.mp he).2.1

@[simp] theorem mem_pi {G : ∀ i, RGraph r (V i)} {e : Finset (∀ i, V i)} :
    e ∈ (pi G).edges ↔ e.card = r ∧ ∀ i, e.image (fun x => x i) ∈ (G i).edges := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ e), h⟩

/-- Projection onto any factor is a hypergraph homomorphism. -/
def piProjection (G : ∀ i, RGraph r (V i)) (i : ι) : Hom (pi G) (G i) where
  toFun := fun x => x i
  map_edge := by intro e he; exact (mem_pi.mp he).2 i

@[simp] theorem piProjection_apply (G : ∀ i, RGraph r (V i)) (i : ι) (x : ∀ i, V i) :
    piProjection G i x = x i := rfl

variable {U : Type*} [DecidableEq U]

/-- Combining coordinate homomorphisms into a homomorphism to the product. -/
noncomputable def piLift [Nonempty ι] {H : RGraph r U} {G : ∀ i, RGraph r (V i)}
    (f : ∀ i, Hom H (G i)) : Hom H (pi G) where
  toFun := fun u i => f i u
  map_edge := by
    intro e he
    apply mem_pi.mpr
    constructor
    · calc
        (e.image (fun u i => f i u)).card = e.card := by
          apply Finset.card_image_iff.mpr
          intro u hu v hv huv
          let i := Classical.choice (inferInstance : Nonempty ι)
          exact (f i).injOn_edge he hu hv (congrFun huv i)
        _ = r := H.uniform e he
    · intro i
      rw [Finset.image_image]
      exact (f i).map_mem he

@[simp] theorem piLift_apply [Nonempty ι] {H : RGraph r U} {G : ∀ i, RGraph r (V i)}
    (f : ∀ i, Hom H (G i)) (u : U) (i : ι) : piLift f u i = f i u := rfl

@[simp] theorem projection_comp_lift [Nonempty ι] {H : RGraph r U}
    {G : ∀ i, RGraph r (V i)} (f : ∀ i, Hom H (G i)) (i : ι) :
    (piProjection G i).comp (piLift f) = f i := by ext; rfl

/-- The universal homomorphism property, equation (2.2) of the paper. -/
theorem hom_pi_iff [Nonempty ι] {H : RGraph r U} {G : ∀ i, RGraph r (V i)} :
    Nonempty (Hom H (pi G)) ↔ ∀ i, Nonempty (Hom H (G i)) := by
  constructor
  · rintro ⟨f⟩ i
    exact ⟨(piProjection G i).comp f⟩
  · intro h
    classical
    exact ⟨piLift (fun i => Classical.choice (h i))⟩

/-- A homomorphism to a product is determined by its coordinate projections. -/
theorem piHom_ext {H : RGraph r U} {G : ∀ i, RGraph r (V i)}
    {f g : Hom H (pi G)} (h : ∀ i, (piProjection G i).comp f = (piProjection G i).comp g) :
    f = g := by
  ext u i
  exact congrArg (fun k : Hom H (G i) => k u) (h i)

/-- Enumerate the vertices of an edge by `Fin r`. -/
noncomputable def edgeEnumeration {H : RGraph r U} {e : Finset U} (he : e ∈ H.edges) :
    Fin r ≃ e :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, H.uniform e he])).symm

/-- Every edge of each factor produces an edge of the product. -/
theorem pi_edges_nonempty [Nonempty ι] (G : ∀ i, RGraph r (V i))
    (h : ∀ i, (G i).edges.Nonempty) : (pi G).edges.Nonempty := by
  classical
  choose e he using h
  let a : Fin r → ∀ i, V i := fun k i => (edgeEnumeration (he i) k).val
  let E : Finset (∀ i, V i) := Finset.univ.image a
  refine ⟨E, mem_pi.mpr ⟨?_, ?_⟩⟩
  · have ha : Function.Injective a := by
      intro k l hkl
      let i := Classical.choice (inferInstance : Nonempty ι)
      apply (edgeEnumeration (he i)).injective
      apply Subtype.ext
      exact congrFun hkl i
    simp only [E, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  · intro i
    have himage : E.image (fun x => x i) = e i := by
      ext v
      simp only [E, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
        exact (edgeEnumeration (he i) k).property
      · intro hv
        obtain ⟨k, hk⟩ := (edgeEnumeration (he i)).surjective ⟨v, hv⟩
        exact ⟨a k, ⟨k, rfl⟩, congrArg Subtype.val hk⟩
    rw [himage]
    exact he i

section Binary

variable {A B C : Type*} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- A binary version with the usual vertex type `A × B`. -/
def prod (H : RGraph r A) (K : RGraph r B) : RGraph r (A × B) where
  edges := Finset.univ.powerset.filter fun e =>
    e.card = r ∧ e.image Prod.fst ∈ H.edges ∧ e.image Prod.snd ∈ K.edges
  uniform := by intro e he; exact (Finset.mem_filter.mp he).2.1

@[simp] theorem mem_prod {H : RGraph r A} {K : RGraph r B} {e : Finset (A × B)} :
    e ∈ (prod H K).edges ↔
      e.card = r ∧ e.image Prod.fst ∈ H.edges ∧ e.image Prod.snd ∈ K.edges := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ e), h⟩

def prodFst (H : RGraph r A) (K : RGraph r B) : Hom (prod H K) H where
  toFun := Prod.fst
  map_edge := by intro e he; exact (mem_prod.mp he).2.1

def prodSnd (H : RGraph r A) (K : RGraph r B) : Hom (prod H K) K where
  toFun := Prod.snd
  map_edge := by intro e he; exact (mem_prod.mp he).2.2

def prodLift {L : RGraph r C} {H : RGraph r A} {K : RGraph r B}
    (f : Hom L H) (g : Hom L K) : Hom L (prod H K) where
  toFun := fun v => (f v, g v)
  map_edge := by
    intro e he
    apply mem_prod.mpr
    refine ⟨?_, ?_, ?_⟩
    · calc
        (e.image (fun v => (f v, g v))).card = e.card := by
          apply Finset.card_image_iff.mpr
          intro u hu v hv huv
          exact f.injOn_edge he hu hv (congrArg Prod.fst huv)
        _ = r := L.uniform e he
    · rw [Finset.image_image]
      exact f.map_mem he
    · rw [Finset.image_image]
      exact g.map_mem he

theorem hom_prod_iff {L : RGraph r C} {H : RGraph r A} {K : RGraph r B} :
    Nonempty (Hom L (prod H K)) ↔ Nonempty (Hom L H) ∧ Nonempty (Hom L K) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨⟨(prodFst H K).comp f⟩, ⟨(prodSnd H K).comp f⟩⟩
  · rintro ⟨⟨f⟩, ⟨g⟩⟩
    exact ⟨prodLift f g⟩

end Binary

end SingleSpectrum.RGraph
