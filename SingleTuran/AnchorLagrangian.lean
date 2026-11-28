/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CollisionJoins
public import SingleTuran.JoinLagrangian
public import Mathlib.Logic.Equiv.Sum

/-! # The exact Lagrangian effect of fixed anchors -/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

theorem addAnchors_zero_eq_relabel (H : RGraph r V) :
    addAnchors H 0 = H.map (Equiv.sumEmpty V (Fin 0)).symm.toEmbedding := by
  apply RGraph.ext
  ext e
  change e ∈ (sumJoin H (RGraph.complete : RGraph 0 (Fin 0))).edges ↔ _
  rw [mem_sumJoin, mem_map]
  constructor
  · rintro ⟨he, _⟩
    refine ⟨e.toLeft, he, ?_⟩
    ext v
    cases v with
    | inl v => simp [Equiv.sumEmpty]
    | inr v => exact Fin.elim0 v
  · rintro ⟨f, hf, rfl⟩
    constructor
    · have heq : (f.image (Equiv.sumEmpty V (Fin 0)).symm.toEmbedding).toLeft = f := by
        ext v
        simp [Equiv.sumEmpty]
      rwa [heq]
    · apply mem_complete.mpr
      rw [Subsingleton.elim
        (f.image (Equiv.sumEmpty V (Fin 0)).symm.toEmbedding).toRight ∅]
      rfl

@[simp] theorem lagrangian_addAnchors_zero (H : RGraph r V) :
    (addAnchors H 0).lagrangian = H.lagrangian := by
  rw [addAnchors_zero_eq_relabel, lagrangian_relabel]

/-- Adding `k` fixed anchor vertices multiplies the Lagrangian by
`α_(r+k)/α_r`.  The zero-anchor case is included. -/
theorem lagrangian_addAnchors (H : RGraph r V) (hr : 0 < r) (k : ℕ) :
    (addAnchors H k).lagrangian = (alpha (r + k) / alpha r) * H.lagrangian := by
  cases k with
  | zero =>
    simp only [lagrangian_addAnchors_zero, Nat.add_zero]
    rw [div_self (alpha_pos hr).ne', one_mul]
  | succ k =>
    change (sumJoin H (singleEdge (k + 1))).lagrangian = _
    rw [lagrangian_sumJoin H (singleEdge (k + 1)) hr (by omega),
      lagrangian_singleEdge (by omega)]
    have hk0 : alpha (k + 1) ≠ 0 := (alpha_pos (by omega)).ne'
    have hr0 : alpha r ≠ 0 := (alpha_pos hr).ne'
    field_simp
    <;> ring

end SingleTuran
