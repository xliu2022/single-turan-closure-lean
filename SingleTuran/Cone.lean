/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Basic
public import Mathlib.Data.Fintype.Option

/-! # Adding one common anchor to every edge -/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {V : Type*} [DecidableEq V]

def liftSome (H : RGraph r V) : RGraph r (Option V) :=
  H.map ⟨Option.some, Option.some_injective V⟩

def addAnchor (H : RGraph r V) : RGraph (r + 1) (Option V) where
  edges := H.edges.image (fun e => insert none (e.image some))
  uniform := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective V), H.uniform a ha]

@[simp] theorem mem_addAnchor {H : RGraph r V} {e : Finset (Option V)} :
    e ∈ (addAnchor H).edges ↔ ∃ a ∈ H.edges, insert none (a.image some) = e :=
  Finset.mem_image

theorem anchor_mem_edge {H : RGraph r V} {e : Finset (Option V)}
    (he : e ∈ (addAnchor H).edges) : none ∈ e := by
  obtain ⟨a, _, rfl⟩ := mem_addAnchor.mp he
  exact Finset.mem_insert_self _ _

theorem anchor_not_mem_liftSome {H : RGraph r V} {e : Finset (Option V)}
    (he : e ∈ (liftSome H).edges) : none ∉ e := by
  obtain ⟨a, _, rfl⟩ := mem_map.mp he
  simp

private theorem anchorEdge_injective :
    Function.Injective (fun e : Finset V => insert none (e.image some)) := by
  intro e f h
  dsimp only at h
  ext v
  have hh : some v ∈ insert none (e.image some) ↔ some v ∈ insert none (f.image some) := by
    rw [h]
  simpa using hh

theorem polynomial_liftSome (H : RGraph r V) (w : Option V → ℝ) :
    (liftSome H).polynomial w = H.polynomial (fun v => w (some v)) :=
  H.polynomial_map _ w

theorem polynomial_addAnchor (H : RGraph r V) (w : Option V → ℝ) :
    (addAnchor H).polynomial w =
      (r + 1 : ℕ) * w none * H.polynomial (fun v => w (some v)) := by
  unfold RGraph.polynomial addAnchor
  dsimp only
  rw [Finset.sum_image anchorEdge_injective.injOn]
  have hterm : ∀ e ∈ H.edges,
      (∏ v ∈ insert none (e.image some), w v) = w none * ∏ v ∈ e, w (some v) := by
    intro e _
    rw [Finset.prod_insert (by simp),
      Finset.prod_image (Option.some_injective V).injOn]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Nat.factorial_succ, Nat.cast_mul]
  ring

def edgeUnion (H K : RGraph r V) : RGraph r V where
  edges := H.edges ∪ K.edges
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact H.uniform e h
    · exact K.uniform e h

theorem polynomial_edgeUnion (H K : RGraph r V) (h : Disjoint H.edges K.edges)
    (w : V → ℝ) : (edgeUnion H K).polynomial w = H.polynomial w + K.polynomial w := by
  simp only [RGraph.polynomial, edgeUnion, Finset.sum_union h]
  ring

theorem liftSome_disjoint_addAnchor (G : RGraph (r + 1) V) (H : RGraph r V) :
    Disjoint (liftSome G).edges (addAnchor H).edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact anchor_not_mem_liftSome he (anchor_mem_edge hf)

end SingleTuran
