/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.ThetaConstruction
public import SingleTuran.Collision

/-! # Collision bounds for the actual two-parameter construction

The auxiliary graph is the complete blow-up of the old auxiliary graph on
the product vertices, with an isolated new anchor.  Labels retain both the
old label and the second coordinate.  Thus the bound depends on the fixed
second template but not on the order of the first template.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph

variable {s L D : ℕ} {V W : Type*}
  [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def thetaAuxiliary (A : SimpleGraph V) : SimpleGraph (Option (V × W)) where
  Adj a b := match a, b with
    | some a, some b => A.Adj a.1 b.1
    | _, _ => False
  symm := by
    constructor
    intro a b h
    cases a <;> cases b <;> simp_all
    exact h.symm
  loopless := by
    constructor
    intro a
    cases a <;> simp

theorem thetaAuxiliary_degree_le (A : SimpleGraph V)
    (hA : ∀ v, Nat.card {t : V // A.Adj v t} ≤ D)
    (w : Option (V × W)) :
    Nat.card {t // (thetaAuxiliary (W := W) A).Adj w t} ≤ Fintype.card W * D := by
  classical
  cases w with
  | none =>
    have hz : Nat.card {t // (thetaAuxiliary (W := W) A).Adj none t} = 0 := by
      apply Nat.card_eq_zero.mpr
      refine Or.inl ⟨fun t => ?_⟩
      have ht := t.property
      cases t.val <;> exact ht
    rw [hz]
    exact Nat.zero_le _
  | some w =>
    let E : {t // (thetaAuxiliary (W := W) A).Adj (some w) t} ≃
        ({t : V // A.Adj w.1 t} × W) := {
      toFun := fun t => match t with
        | ⟨none, h⟩ => False.elim h
        | ⟨some (v, u), h⟩ => (⟨v, h⟩, u)
      invFun := fun t => ⟨some (t.1.val, t.2), t.1.property⟩
      left_inv := by
        rintro ⟨t, ht⟩
        cases t with
        | none => exact False.elim ht
        | some t => rfl
      right_inv := by intro t; rfl }
    rw [Nat.card_congr E, Nat.card_prod, Nat.card_eq_fintype_card (α := W), Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (hA w.1)

noncomputable def thetaCollisionData
    {G : RGraph (s + 1) V} (C : CollisionData G L D) (F : RGraph s W) :
    CollisionData (thetaGraph G F) (L * Fintype.card W + 1) (Fintype.card W * D) := by
  classical
  let code : Option (Fin L × W) ≃ Fin (L * Fintype.card W + 1) :=
    Fintype.equivFinOfCardEq (by simp)
  let label : Option (V × W) → Fin (L * Fintype.card W + 1) :=
    fun t => code (t.map (fun v => (C.label v.1, v.2)))
  refine {
    label := label
    auxiliary := thetaAuxiliary C.auxiliary
    degree_le := thetaAuxiliary_degree_le C.auxiliary C.degree_le
    collision := ?_ }
  intro e he a ha b hb hab hlabel
  have hl : a.map (fun v => (C.label v.1, v.2)) =
      b.map (fun v => (C.label v.1, v.2)) := code.injective hlabel
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (hab rfl)
    | some b => simp at hl
  | some a =>
    cases b with
    | none => simp at hl
    | some b =>
      have hl' : C.label a.1 = C.label b.1 ∧ a.2 = b.2 := by
        simpa using hl
      have hab' : a ≠ b := fun h => hab (congrArg some h)
      have hfirst : a.1 ≠ b.1 := by
        intro h
        exact hab' (Prod.ext h hl'.2)
      rcases Finset.mem_union.mp he with hi | hz
      · obtain ⟨q, hq, heq⟩ := mem_map.mp hi
        have heq' : q.image some = e := heq
        rw [← heq'] at ha hb ⊢
        have haq : a ∈ q := by simpa using ha
        have hbq : b ∈ q := by simpa using hb
        have hG : q.image Prod.fst ∈ G.edges := (mem_samplePullback.mp hq).2
        obtain ⟨v, hv, hadj⟩ := C.collision _ hG a.1
          (Finset.mem_image.mpr ⟨a, haq, rfl⟩) b.1
          (Finset.mem_image.mpr ⟨b, hbq, rfl⟩) hfirst hl'.1
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨some t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, hadj⟩
      · obtain ⟨q, hq, heq⟩ := mem_addAnchor.mp hz
        rw [← heq] at ha hb
        have haq : a ∈ q := by simpa using ha
        have hbq : b ∈ q := by simpa using hb
        have hinj : Set.InjOn Prod.snd (q : Set (V × W)) := by
          apply Finset.card_image_iff.mp
          rw [F.uniform _ (mem_samplePullback.mp hq).2,
            (F.samplePullback Prod.snd).uniform q hq]
        exact False.elim (hab' (hinj haq hbq hl'.2))

theorem thetaGraph_hasBoundedCollision
    {G : RGraph (s + 1) V} (hG : HasBoundedCollision G L D) (F : RGraph s W) :
    HasBoundedCollision (thetaGraph G F)
      (L * Fintype.card W + 1) (Fintype.card W * D) := by
  obtain ⟨C⟩ := hG
  exact ⟨thetaCollisionData C F⟩

/-- The complete concrete assertion of Lemma 4.1, including its finite
collision bounds and its exact normalized Lagrangian. -/
theorem thetaGraph_spec [Nonempty V] [Nonempty W]
    {G : RGraph (s + 1) V} (hG : HasBoundedCollision G L D) (F : RGraph s W)
    (hs : 0 < s) :
    (thetaGraph G F).lagrangian = theta (s + 1) G.lagrangian F.lagrangian ∧
      HasBoundedCollision (thetaGraph G F)
        (L * Fintype.card W + 1) (Fintype.card W * D) :=
  ⟨lagrangian_thetaGraph G F hs, thetaGraph_hasBoundedCollision hG F⟩

end SingleTuran
