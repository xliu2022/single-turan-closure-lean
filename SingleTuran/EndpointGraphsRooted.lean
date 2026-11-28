/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointGraphsBasic

/-! # The graph and root terms in the endpoint construction -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def pairedQuad (p : I × I) : Quad I := (p.1, p.1, p.2, p.2)

theorem pairedQuad_injective : Function.Injective (pairedQuad (I := I)) := by
  intro p q hpq
  exact Prod.ext (congrArg (fun t : Quad I => t.1) hpq)
    (congrArg (fun t : Quad I => t.2.2.1) hpq)

/-- Each undirected edge of `T` gives both of its two oriented quartet edges. -/
def graphGT (T : SimpleGraph I) : RGraph 4 (Vertex I) := by
  classical
  exact fourPartite ((univ.filter fun p : I × I => T.Adj p.1 p.2).image pairedQuad)

theorem polynomial_graphGT (T : SimpleGraph I) [DecidableRel T.Adj] (a b c d : I → ℝ) :
    (graphGT T).polynomial (weight a b c d) =
      24 * ∑ i, ∑ j, if T.Adj i j then a i * b i * c j * d j else 0 := by
  classical
  rw [graphGT, polynomial_fourPartite, sum_image pairedQuad_injective.injOn]
  simp only [pairedQuad, sum_filter, Fintype.sum_prod_type]

theorem graphGT_subgraph (T : SimpleGraph I) :
    (graphGT T).edges ⊆ (graphW (I := I)).edges :=
  fourPartite_mono (subset_univ _)

def rootLeftQuad (root : I) (p : I × I) : Quad I := (root, root, p.1, p.2)
def rootRightQuad (root : I) (p : I × I) : Quad I := (p.1, p.2, root, root)

theorem rootLeftQuad_injective (root : I) : Function.Injective (rootLeftQuad root) := by
  intro p q hpq
  exact congrArg (fun t : Quad I => t.2.2) hpq

theorem rootRightQuad_injective (root : I) : Function.Injective (rootRightQuad root) := by
  intro p q hpq
  exact Prod.ext (congrArg (fun t : Quad I => t.1) hpq)
    (congrArg (fun t : Quad I => t.2.1) hpq)

def rootPairIndices (root : I) : Finset (I × I) := univ.erase (root, root)

def rootLeftQuads (root : I) : Finset (Quad I) :=
  (rootPairIndices root).image (rootLeftQuad root)
def rootRightQuads (root : I) : Finset (Quad I) :=
  (rootPairIndices root).image (rootRightQuad root)

theorem rootQuads_disjoint (root : I) : Disjoint (rootLeftQuads root) (rootRightQuads root) := by
  apply disjoint_left.mpr
  intro q hqL hqR
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hqL
  obtain ⟨p', hp', heq⟩ := mem_image.mp hqR
  have hpEq : p = (root, root) := (congrArg (fun t : Quad I => t.2.2) heq).symm
  exact (mem_erase.mp hp).1 hpEq

/-- The two root pairs are used exclusively: the common matching edge is omitted. -/
def graphG0 (root : I) : RGraph 4 (Vertex I) :=
  fourPartite (rootLeftQuads root ∪ rootRightQuads root)

theorem graphG0_subgraph (root : I) :
    (graphG0 root).edges ⊆ (graphW (I := I)).edges :=
  fourPartite_mono (subset_univ _)

theorem sum_pair_erase (f g : I → ℝ) (root : I) :
    (∑ p ∈ rootPairIndices root, f p.1 * g p.2) =
      (∑ i, f i) * (∑ j, g j) - f root * g root := by
  have hsum := sum_erase_add (univ (α := I × I)) (fun p => f p.1*g p.2)
    (mem_univ (root, root))
  have hfull : (∑ p : I × I, f p.1*g p.2) = (∑ i, f i) * (∑ j, g j) := by
    simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  rw [hfull] at hsum
  dsimp [rootPairIndices]
  linarith

theorem polynomial_graphG0_sums (root : I) (a b c d : I → ℝ) :
    (graphG0 root).polynomial (weight a b c d) =
      24 * ((∑ p ∈ rootPairIndices root, a root*b root*c p.1*d p.2) +
        ∑ p ∈ rootPairIndices root, a p.1*b p.2*c root*d root) := by
  rw [graphG0, polynomial_fourPartite, sum_union (rootQuads_disjoint root)]
  simp only [rootLeftQuads, rootRightQuads,
    sum_image (rootLeftQuad_injective root).injOn,
    sum_image (rootRightQuad_injective root).injOn, rootLeftQuad, rootRightQuad]

theorem polynomial_graphG0 (root : I) (a b c d : I → ℝ) :
    (graphG0 root).polynomial (weight a b c d) =
      24 * (a root*b root*((∑ i, c i)*(∑ i, d i)) +
        c root*d root*((∑ i, a i)*(∑ i, b i)) - 2*(a root*b root*c root*d root)) := by
  rw [polynomial_graphG0_sums]
  have hleft : (∑ p ∈ rootPairIndices root, a root*b root*c p.1*d p.2) =
      a root*b root * ∑ p ∈ rootPairIndices root, c p.1*d p.2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    ring
  have hright : (∑ p ∈ rootPairIndices root, a p.1*b p.2*c root*d root) =
      c root*d root * ∑ p ∈ rootPairIndices root, a p.1*b p.2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    ring
  rw [hleft, hright, sum_pair_erase, sum_pair_erase]
  ring

end SingleTuran.Endpoint
