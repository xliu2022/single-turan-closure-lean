/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointPartiteUtilities
public import Mathlib.Logic.Equiv.Sum

/-! # The literal auxiliary three-graphs

The successor is any permutation of the finite index type. The cyclic
construction specializes it to `finRotate n`. Each fiber is a complete
tripartite three-graph, with its unique `x`-vertex identifying the fiber.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

abbrev AuxVertex (I : Type*) := (I ⊕ I) ⊕ Bool

def auxX {I : Type*} (i : I) : AuxVertex I := Sum.inl (Sum.inl i)
def auxY {I : Type*} (i : I) : AuxVertex I := Sum.inl (Sum.inr i)
def auxZ0 {I : Type*} : AuxVertex I := Sum.inr false
def auxZ {I : Type*} : AuxVertex I := Sum.inr true

def auxWeight {I : Type*} (a b : I → ℝ) (d0 d : ℝ) : AuxVertex I → ℝ :=
  Sum.elim (Sum.elim a b) (fun t => if t then d else d0)

@[simp] theorem auxWeight_x {I : Type*} (a b : I → ℝ) (d0 d : ℝ) (i : I) :
    auxWeight a b d0 d (auxX i) = a i := rfl
@[simp] theorem auxWeight_y {I : Type*} (a b : I → ℝ) (d0 d : ℝ) (i : I) :
    auxWeight a b d0 d (auxY i) = b i := rfl
@[simp] theorem auxWeight_z0 {I : Type*} (a b : I → ℝ) (d0 d : ℝ) :
    auxWeight a b d0 d auxZ0 = d0 := rfl
@[simp] theorem auxWeight_z {I : Type*} (a b : I → ℝ) (d0 d : ℝ) :
    auxWeight a b d0 d auxZ = d := rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

def p1Middle (i : I) : Finset (AuxVertex I) := {auxY i, auxZ0}
def p1Right (i : I) : Finset (AuxVertex I) :=
  insert auxZ ((univ.erase i).image auxY)

theorem auxY_injective : Function.Injective (auxY (I := I)) := by
  intro i j hij
  exact Sum.inr.inj (Sum.inl.inj hij)

theorem p1_disjoint_left_middle (i : I) : Disjoint ({auxX i} : Finset (AuxVertex I)) (p1Middle i) := by
  simp [p1Middle, auxX, auxY, auxZ0]

theorem p1_disjoint_left_right (i : I) : Disjoint ({auxX i} : Finset (AuxVertex I)) (p1Right i) := by
  simp [p1Right, auxX, auxY, auxZ]

theorem p1_disjoint_middle_right (i : I) : Disjoint (p1Middle i) (p1Right i) := by
  apply disjoint_left.mpr
  intro v hv hvr
  rcases mem_insert.mp hv with rfl | hv
  · simpa [p1Right, auxY, auxZ] using hvr
  · have hv' := mem_singleton.mp hv
    subst v
    simpa [p1Right, auxY, auxZ0, auxZ] using hvr

def p1Fiber (i : I) : RGraph 3 (AuxVertex I) :=
  tripleComplete {auxX i} (p1Middle i) (p1Right i)
    (p1_disjoint_left_middle i) (p1_disjoint_left_right i) (p1_disjoint_middle_right i)

theorem mem_p1Fiber {i : I} {e : Finset (AuxVertex I)} :
    e ∈ (p1Fiber i).edges ↔
      ∃ v ∈ p1Middle i, ∃ w ∈ p1Right i, {auxX i, v, w} = e := by
  rw [p1Fiber, mem_tripleComplete]
  simp only [mem_singleton, exists_eq_left]

theorem auxX_mem_p1Fiber {i : I} {e : Finset (AuxVertex I)}
    (he : e ∈ (p1Fiber i).edges) (j : I) : auxX j ∈ e ↔ j = i := by
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_p1Fiber.mp he
  rcases mem_insert.mp hv with rfl | hv
  · rcases mem_insert.mp hw with rfl | hw
    · simp [auxX, auxY, auxZ]
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
      simp [auxX, auxY]
  · have hv' := mem_singleton.mp hv
    subst v
    rcases mem_insert.mp hw with rfl | hw
    · simp [auxX, auxZ0, auxZ]
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
      simp [auxX, auxY, auxZ0]

theorem p1Fiber_edges_disjoint : Pairwise fun i j : I => Disjoint (p1Fiber i).edges (p1Fiber j).edges := by
  intro i j hij
  apply disjoint_left.mpr
  intro e hei hej
  exact hij ((auxX_mem_p1Fiber hej i).mp ((auxX_mem_p1Fiber hei i).mpr rfl))

def graphP1 : RGraph 3 (AuxVertex I) := indexedUnion p1Fiber

theorem sum_p1Right (b : I → ℝ) (a : I → ℝ) (d0 d : ℝ) (i : I) :
    (∑ v ∈ p1Right i, auxWeight a b d0 d v) = (∑ j, b j) - b i + d := by
  rw [p1Right, sum_insert (by simp [auxY, auxZ]), sum_image auxY_injective.injOn]
  simp only [auxWeight_z, auxWeight_y]
  have hsum := sum_erase_add (univ (α := I)) b (mem_univ i)
  linarith

theorem polynomial_p1Fiber (i : I) (a b : I → ℝ) (d0 d : ℝ) :
    (p1Fiber i).polynomial (auxWeight a b d0 d) =
      6 * a i * (b i + d0) * ((∑ j, b j) - b i + d) := by
  rw [p1Fiber, polynomial_tripleComplete, sum_p1Right]
  simp [p1Middle, auxX, auxY, auxZ0, auxWeight]

theorem polynomial_graphP1 (a b : I → ℝ) (d0 d : ℝ) :
    (graphP1 (I := I)).polynomial (auxWeight a b d0 d) =
      6 * ∑ i, a i * (b i + d0) * ((∑ j, b j) - b i + d) := by
  rw [graphP1, polynomial_indexedUnion _ p1Fiber_edges_disjoint]
  simp only [polynomial_p1Fiber, mul_assoc, mul_sum]

def auxTurn (σ : I ≃ I) : AuxVertex I ≃ AuxVertex I where
  toFun := Sum.elim (Sum.elim (fun i => auxY (σ.symm i)) auxX) Sum.inr
  invFun := Sum.elim (Sum.elim auxY (fun i => auxX (σ i))) Sum.inr
  left_inv := by
    rintro ((i | i) | b) <;> simp [auxX, auxY]
  right_inv := by
    rintro ((i | i) | b) <;> simp [auxX, auxY]

@[simp] theorem auxTurn_x (σ : I ≃ I) (i : I) : auxTurn σ (auxX i) = auxY (σ.symm i) := rfl
@[simp] theorem auxTurn_y (σ : I ≃ I) (i : I) : auxTurn σ (auxY i) = auxX i := rfl
@[simp] theorem auxTurn_z0 (σ : I ≃ I) : auxTurn σ (auxZ0 (I := I)) = auxZ0 := rfl
@[simp] theorem auxTurn_z (σ : I ≃ I) : auxTurn σ (auxZ (I := I)) = auxZ := rfl

def graphP2 (σ : I ≃ I) : RGraph 3 (AuxVertex I) :=
  (graphP1 (I := I)).map (auxTurn σ).toEmbedding

theorem auxWeight_auxTurn (σ : I ≃ I) (a b : I → ℝ) (d0 d : ℝ) :
    (fun v => auxWeight a b d0 d (auxTurn σ v)) =
      auxWeight (fun i => b (σ.symm i)) a d0 d := by
  funext v
  rcases v with ((i | i) | t) <;> rfl

theorem polynomial_graphP2 (σ : I ≃ I) (a b : I → ℝ) (d0 d : ℝ) :
    (graphP2 σ).polynomial (auxWeight a b d0 d) =
      6 * ∑ i, b i * (a (σ i) + d0) * ((∑ j, a j) - a (σ i) + d) := by
  rw [graphP2, RGraph.polynomial_map]
  change (graphP1 (I := I)).polynomial (fun v => auxWeight a b d0 d (auxTurn σ v)) = _
  rw [auxWeight_auxTurn, polynomial_graphP1]
  congr 1
  symm
  apply Fintype.sum_equiv σ
  intro i
  simp

end SingleTuran.Endpoint
