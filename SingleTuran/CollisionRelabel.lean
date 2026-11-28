/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.Collision
public import SingleSpectrum.Lagrangian.Support
public import SingleSpectrum.Turan.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Relabelling bounded collision data -/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph

variable {r L D : ℕ} {V W : Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

def CollisionData.relabel {H : RGraph r V} (C : CollisionData H L D) (e : V ≃ W) :
    CollisionData (H.map e.toEmbedding) L D where
  label := fun w => C.label (e.symm w)
  auxiliary := C.auxiliary.comap e.symm
  degree_le := by
    intro w
    let q : {v : W // (C.auxiliary.comap e.symm).Adj w v} ≃
        {v : V // C.auxiliary.Adj (e.symm w) v} :=
      Equiv.subtypeEquiv e.symm (fun _ => Iff.rfl)
    rw [Nat.card_congr q]
    exact C.degree_le (e.symm w)
  collision := by
    intro s hs u hu v hv huv hlabel
    obtain ⟨s₀, hs₀, rfl⟩ := mem_map.mp hs
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    have hne : u₀ ≠ v₀ := by
      intro h
      apply huv
      exact congrArg e h
    have hcol : C.label u₀ = C.label v₀ := by simpa using hlabel
    obtain ⟨w, hw, hadj⟩ := C.collision s₀ hs₀ u₀ hu₀ v₀ hv₀ hne hcol
    refine ⟨e w, Finset.mem_image.mpr ⟨w, hw, rfl⟩, ?_⟩
    simpa using hadj

theorem HasBoundedCollision.relabel {H : RGraph r V}
    (hH : HasBoundedCollision H L D) (e : V ≃ W) :
    HasBoundedCollision (H.map e.toEmbedding) L D := by
  obtain ⟨C⟩ := hH
  exact ⟨C.relabel e⟩

theorem lagrangian_relabel (H : RGraph r V) (e : V ≃ W) :
    (H.map e.toEmbedding).lagrangian = H.lagrangian :=
  le_antisymm (H.mapEquivInverse e).toHom.lagrangian_le
    (H.mapEmbedding e.toEmbedding).toHom.lagrangian_le

end SingleTuran
