/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CollisionRelabel
public import SingleTuran.ThetaCollision
public import Mathlib.Topology.Sequences

/-! # Closures of actual finite template values

The vertex sets are `Fin (n+1)`, so optimal probability weights always
exist. Empty edge sets are permitted and represent zero. The collision
bounds are fixed before taking a closure or choosing an approximating
sequence; they do not depend on its accuracy.
-/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum SingleSpectrum.RGraph
open scoped Topology

def bcValues (d L D : ℕ) : Set ℝ :=
  {b | ∃ n : ℕ, ∃ T : RGraph d (Fin (n + 1)),
    HasBoundedCollision T L D ∧ T.lagrangian = b}

def bcClosure (d L D : ℕ) : Set ℝ := closure (bcValues d L D)

def lagrangianValues (d : ℕ) : Set ℝ :=
  {b | ∃ n : ℕ, ∃ T : RGraph d (Fin (n + 1)), T.lagrangian = b}

def lagrangianClosure (d : ℕ) : Set ℝ := closure (lagrangianValues d)

theorem isClosed_bcClosure (d L D : ℕ) : IsClosed (bcClosure d L D) := isClosed_closure

theorem isClosed_lagrangianClosure (d : ℕ) : IsClosed (lagrangianClosure d) := isClosed_closure

theorem bcValues_mono {d L D L' D' : ℕ} (hL : L ≤ L') (hD : D ≤ D') :
    bcValues d L D ⊆ bcValues d L' D' := by
  rintro b ⟨n, T, hT, hval⟩
  exact ⟨n, T, hT.mono hL hD, hval⟩

theorem bcClosure_mono {d L D L' D' : ℕ} (hL : L ≤ L') (hD : D ≤ D') :
    bcClosure d L D ⊆ bcClosure d L' D' := closure_mono (bcValues_mono hL hD)

theorem bcValues_subset_lagrangianValues (d L D : ℕ) :
    bcValues d L D ⊆ lagrangianValues d := by
  rintro b ⟨n, T, _, hval⟩
  exact ⟨n, T, hval⟩

theorem bcClosure_subset_lagrangianClosure (d L D : ℕ) :
    bcClosure d L D ⊆ lagrangianClosure d :=
  closure_mono (bcValues_subset_lagrangianValues d L D)

theorem lagrangianValues_subset_unit (d : ℕ) :
    lagrangianValues d ⊆ Icc (0 : ℝ) 1 := by
  rintro b ⟨n, T, rfl⟩
  exact ⟨T.lagrangian_nonneg, T.lagrangian_le_one⟩

theorem lagrangianClosure_subset_unit (d : ℕ) :
    lagrangianClosure d ⊆ Icc (0 : ℝ) 1 :=
  closure_minimal (lagrangianValues_subset_unit d) isClosed_Icc

theorem bcClosure_subset_unit (d L D : ℕ) :
    bcClosure d L D ⊆ Icc (0 : ℝ) 1 :=
  (bcClosure_subset_lagrangianClosure d L D).trans (lagrangianClosure_subset_unit d)

theorem lagrangian_mem_values {d : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] [Nonempty V] (T : RGraph d V) :
    T.lagrangian ∈ lagrangianValues d := by
  let n := Fintype.card V - 1
  have hn : Fintype.card V = n + 1 := by
    dsimp [n]
    have h := Fintype.card_pos (α := V)
    omega
  let e : V ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  exact ⟨n, T.map e.toEmbedding, lagrangian_relabel T e⟩

theorem lagrangian_mem_bcValues {d L D : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] [Nonempty V] {T : RGraph d V}
    (hT : HasBoundedCollision T L D) : T.lagrangian ∈ bcValues d L D := by
  let n := Fintype.card V - 1
  have hn : Fintype.card V = n + 1 := by
    dsimp [n]
    have h := Fintype.card_pos (α := V)
    omega
  let e : V ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  exact ⟨n, T.map e.toEmbedding, hT.relabel e, lagrangian_relabel T e⟩

/-- Every closure point has actual finite approximants with the same bounds. -/
theorem exists_bc_sequence {d L D : ℕ} {b : ℝ} (hb : b ∈ bcClosure d L D) :
    ∃ n : ℕ → ℕ, ∃ T : ∀ k, RGraph d (Fin (n k + 1)),
      (∀ k, HasBoundedCollision (T k) L D) ∧
      Tendsto (fun k => (T k).lagrangian) atTop (𝓝 b) := by
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hb
  choose n T hT hval using hx
  refine ⟨n, T, hT, ?_⟩
  simpa only [hval] using hlim

theorem exists_lagrangian_sequence {d : ℕ} {b : ℝ}
    (hb : b ∈ lagrangianClosure d) :
    ∃ n : ℕ → ℕ, ∃ T : ∀ k, RGraph d (Fin (n k + 1)),
      Tendsto (fun k => (T k).lagrangian) atTop (𝓝 b) := by
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hb
  choose n T hval using hx
  refine ⟨n, T, ?_⟩
  simpa only [hval] using hlim

/-- The concrete graph construction acts on a closure with uniform finite
bounds, when the second coefficient graph has been fixed. -/
theorem theta_mem_bcClosure {s L D : ℕ} (hs : 0 < s)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (F : RGraph s W) {b : ℝ} (hb : b ∈ bcClosure (s + 1) L D) :
    theta (s + 1) b F.lagrangian ∈
      bcClosure (s + 1) (L * Fintype.card W + 1) (Fintype.card W * D) := by
  have hclosed : IsClosed {x : ℝ | theta (s + 1) x F.lagrangian ∈
      bcClosure (s + 1) (L * Fintype.card W + 1) (Fintype.card W * D)} :=
    (isClosed_bcClosure _ _ _).preimage (continuous_theta_left _ _)
  apply closure_minimal (t := {x : ℝ | theta (s + 1) x F.lagrangian ∈
    bcClosure (s + 1) (L * Fintype.card W + 1) (Fintype.card W * D)}) ?_ hclosed hb
  rintro x ⟨n, G, hG, rfl⟩
  apply subset_closure
  rw [← lagrangian_thetaGraph G F hs]
  exact lagrangian_mem_bcValues (thetaGraph_hasBoundedCollision hG F)

/-- Keeping the old class and the transferred class needs only the larger
of their two label and degree bounds. -/
theorem theta_interval_extension {s L D : ℕ} (hs : 0 < s)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (F : RGraph s W) {a v : ℝ} (hav : a ≤ v)
    (hI : Icc a v ⊆ bcClosure (s + 1) L D)
    (hoverlap : theta (s + 1) a F.lagrangian ≤ v) :
    Icc a (theta (s + 1) v F.lagrangian) ⊆
      bcClosure (s + 1) (max L (L * Fintype.card W + 1))
        (max D (Fintype.card W * D)) := by
  intro x hx
  by_cases hv : x ≤ v
  · exact bcClosure_mono (le_max_left _ _) (le_max_left _ _) (hI ⟨hx.1, hv⟩)
  · have hxa : theta (s + 1) a F.lagrangian ≤ x := hoverlap.trans (le_of_not_ge hv)
    obtain ⟨b, hb, hbx⟩ := intermediate_value_Icc hav
      (continuous_theta_left (s + 1) F.lagrangian).continuousOn ⟨hxa, hx.2⟩
    rw [← hbx]
    exact bcClosure_mono (le_max_right _ _) (le_max_right _ _)
      (theta_mem_bcClosure hs F (hI hb))

end SingleTuran
