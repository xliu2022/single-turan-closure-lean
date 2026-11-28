/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.JoinPolynomials

/-! # Small disjoint-part and indexed-union constructors -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

theorem polynomial_completeOn_one (A : Finset V) (x : V → ℝ) :
    (completeOn 1 A).polynomial x = ∑ v ∈ A, x v := by
  simp [RGraph.polynomial, completeOn, powersetCard_one]

theorem join_supported {a b : ℕ} (G : RGraph a V) (H : RGraph b V)
    (A B : Finset V) (hG : SupportedOn G A) (hH : SupportedOn H B)
    (hAB : Disjoint A B) :
    SupportedOn (disjointJoin G H (hG.disjointEdgeSupports hH hAB)) (A ∪ B) := by
  intro e he
  obtain ⟨g, hg, h, hh, rfl⟩ := mem_disjointJoin.mp he
  exact union_subset_union (hG g hg) (hH h hh)

def tripleComplete (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) : RGraph 3 V :=
  disjointJoin (completeOn 1 A)
    (disjointJoin (completeOn 1 B) (completeOn 1 C)
      ((completeOn_supported 1 B).disjointEdgeSupports (completeOn_supported 1 C) hBC))
    ((completeOn_supported 1 A).disjointEdgeSupports
      (join_supported _ _ B C (completeOn_supported 1 B) (completeOn_supported 1 C) hBC)
      (disjoint_union_right.mpr ⟨hAB, hAC⟩))

theorem mem_tripleComplete {A B C : Finset V}
    {hAB : Disjoint A B} {hAC : Disjoint A C} {hBC : Disjoint B C} {e : Finset V} :
    e ∈ (tripleComplete A B C hAB hAC hBC).edges ↔
      ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, {a, b, c} = e := by
  constructor
  · intro he
    obtain ⟨g, hg, h, hh, hgh⟩ := mem_disjointJoin.mp he
    obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_completeOn.mp hg).2
    have ha : a ∈ A := (mem_completeOn.mp hg).1 (mem_singleton_self _)
    obtain ⟨gb, hgb, gc, hgc, hbc⟩ := mem_disjointJoin.mp hh
    obtain ⟨b, rfl⟩ := card_eq_one.mp (mem_completeOn.mp hgb).2
    obtain ⟨c, rfl⟩ := card_eq_one.mp (mem_completeOn.mp hgc).2
    have hb : b ∈ B := (mem_completeOn.mp hgb).1 (mem_singleton_self _)
    have hc : c ∈ C := (mem_completeOn.mp hgc).1 (mem_singleton_self _)
    refine ⟨a, ha, b, hb, c, hc, ?_⟩
    rw [← hbc] at hgh
    simpa only [singleton_union] using hgh
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    apply mem_disjointJoin.mpr
    refine ⟨{a}, mem_completeOn.mpr ⟨singleton_subset_iff.mpr ha, card_singleton _⟩,
      {b, c}, ?_, by simp [Finset.insert_comm]⟩
    apply mem_disjointJoin.mpr
    exact ⟨{b}, mem_completeOn.mpr ⟨singleton_subset_iff.mpr hb, card_singleton _⟩,
      {c}, mem_completeOn.mpr ⟨singleton_subset_iff.mpr hc, card_singleton _⟩, by simp⟩

theorem polynomial_tripleComplete (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (x : V → ℝ) :
    (tripleComplete A B C hAB hAC hBC).polynomial x =
      6 * (∑ v ∈ A, x v) * (∑ v ∈ B, x v) * (∑ v ∈ C, x v) := by
  rw [tripleComplete, polynomial_disjointJoin, polynomial_disjointJoin]
  simp only [polynomial_completeOn_one]
  norm_num
  ring

variable {J : Type*} [Fintype J] [DecidableEq J] {r : ℕ}

def indexedUnion (H : J → RGraph r V) : RGraph r V where
  edges := univ.biUnion fun i => (H i).edges
  uniform := by
    intro e he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
    exact (H i).uniform e hei

@[simp] theorem mem_indexedUnion (H : J → RGraph r V) (e : Finset V) :
    e ∈ (indexedUnion H).edges ↔ ∃ i, e ∈ (H i).edges := by
  simp [indexedUnion]

theorem polynomial_indexedUnion (H : J → RGraph r V)
    (hdisj : Pairwise fun i j => Disjoint (H i).edges (H j).edges) (x : V → ℝ) :
    (indexedUnion H).polynomial x = ∑ i, (H i).polynomial x := by
  unfold RGraph.polynomial indexedUnion
  rw [sum_biUnion]
  · exact mul_sum _ _ _
  · intro i hi j hj hij
    exact hdisj hij

end SingleTuran.Endpoint
