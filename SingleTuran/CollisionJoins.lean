/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CollisionRelabel
public import SingleTuran.SumJoins
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Bounded collision data for joins and fixed anchors -/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph

variable {a b L₁ L₂ D₁ D₂ : ℕ} {V W : Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

private def sumNeighborLeftEquiv (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    {z : V ⊕ W // (G.sum H).Adj (Sum.inl v) z} ≃ {u : V // G.Adj v u} where
  toFun := fun z => by
    rcases z with ⟨u | w, hz⟩
    · exact ⟨u, hz⟩
    · exact False.elim (by simpa using hz)
  invFun := fun u => ⟨Sum.inl u.val, u.property⟩
  left_inv := by
    rintro ⟨u | w, hz⟩
    · rfl
    · exact False.elim (by simpa using hz)
  right_inv := by intro u; rfl

private def sumNeighborRightEquiv (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    {z : V ⊕ W // (G.sum H).Adj (Sum.inr w) z} ≃ {u : W // H.Adj w u} where
  toFun := fun z => by
    rcases z with ⟨v | u, hz⟩
    · exact False.elim (by simpa using hz)
    · exact ⟨u, hz⟩
  invFun := fun u => ⟨Sum.inr u.val, u.property⟩
  left_inv := by
    rintro ⟨v | u, hz⟩
    · exact False.elim (by simpa using hz)
    · rfl
  right_inv := by intro u; rfl

/-- Labels from the two sides are kept disjoint.  The auxiliary graph is
their disjoint sum, so its maximum degree is the maximum of the old bounds. -/
def CollisionData.sumJoin {G : RGraph a V} {H : RGraph b W}
    (C : CollisionData G L₁ D₁) (E : CollisionData H L₂ D₂) :
    CollisionData (sumJoin G H) (L₁ + L₂) (max D₁ D₂) where
  label := fun z => finSumFinEquiv (Sum.map C.label E.label z)
  auxiliary := C.auxiliary.sum E.auxiliary
  degree_le := by
    intro z
    cases z with
    | inl v =>
      rw [Nat.card_congr (sumNeighborLeftEquiv C.auxiliary E.auxiliary v)]
      exact (C.degree_le v).trans (le_max_left _ _)
    | inr w =>
      rw [Nat.card_congr (sumNeighborRightEquiv C.auxiliary E.auxiliary w)]
      exact (E.degree_le w).trans (le_max_right _ _)
  collision := by
    intro e he u hu v hv huv hlabel
    have hparts := mem_sumJoin.mp he
    have hlabels := finSumFinEquiv.injective hlabel
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        have hcol : C.label u = C.label v := Sum.inl.inj hlabels
        obtain ⟨w, hw, hadj⟩ := C.collision e.toLeft hparts.1 u
          (Finset.mem_toLeft.mpr hu) v (Finset.mem_toLeft.mpr hv)
          (fun h => huv (congrArg Sum.inl h)) hcol
        exact ⟨Sum.inl w, Finset.mem_toLeft.mp hw, hadj⟩
      | inr v => cases hlabels
    | inr u =>
      cases v with
      | inl v => cases hlabels
      | inr v =>
        have hcol : E.label u = E.label v := Sum.inr.inj hlabels
        obtain ⟨w, hw, hadj⟩ := E.collision e.toRight hparts.2 u
          (Finset.mem_toRight.mpr hu) v (Finset.mem_toRight.mpr hv)
          (fun h => huv (congrArg Sum.inr h)) hcol
        exact ⟨Sum.inr w, Finset.mem_toRight.mp hw, hadj⟩

theorem HasBoundedCollision.sumJoin {G : RGraph a V} {H : RGraph b W}
    (hG : HasBoundedCollision G L₁ D₁) (hH : HasBoundedCollision H L₂ D₂) :
    HasBoundedCollision (sumJoin G H) (L₁ + L₂) (max D₁ D₂) := by
  obtain ⟨C⟩ := hG
  obtain ⟨E⟩ := hH
  exact ⟨C.sumJoin E⟩

def CollisionData.ofInjectiveLabels {r L : ℕ} (H : RGraph r V)
    (label : V → Fin L) (hinj : Function.Injective label) : CollisionData H L 0 where
  label := label
  auxiliary := ⊥
  degree_le := by
    intro v
    rw [Nat.card_eq_fintype_card]
    simp
  collision := by
    intro e he u hu v hv huv hlabel
    exact False.elim (huv (hinj hlabel))

def singleEdgeCollision (k : ℕ) :
    CollisionData (RGraph.complete : RGraph k (Fin k)) k 0 :=
  CollisionData.ofInjectiveLabels _ id Function.injective_id

def addAnchors {r : ℕ} (H : RGraph r V) (k : ℕ) : RGraph (r + k) (V ⊕ Fin k) :=
  sumJoin H (RGraph.complete : RGraph k (Fin k))

def CollisionData.addAnchors {r L D : ℕ} {H : RGraph r V}
    (C : CollisionData H L D) (k : ℕ) : CollisionData (addAnchors H k) (L + k) D := by
  simpa only [SingleTuran.addAnchors, max_eq_left (Nat.zero_le D)] using
    C.sumJoin (singleEdgeCollision k)

theorem HasBoundedCollision.addAnchors {r L D : ℕ} {H : RGraph r V}
    (hH : HasBoundedCollision H L D) (k : ℕ) :
    HasBoundedCollision (addAnchors H k) (L + k) D := by
  obtain ⟨C⟩ := hH
  exact ⟨C.addAnchors k⟩

end SingleTuran
