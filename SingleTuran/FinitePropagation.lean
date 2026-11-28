/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CollisionClasses
public import SingleTuran.ThetaBounds

/-! # Finite propagation with uniform collision bounds

Each application of the transfer uses one fixed finite coefficient graph.
Only finitely many applications are made before obtaining a requested
endpoint. Thus a single pair of collision bounds works for the entire
resulting interval, independently of the accuracy of approximation.
-/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum SingleSpectrum.RGraph
open scoped Topology

def HasBCInterval (d : ℕ) (a b : ℝ) : Prop :=
  ∃ L D : ℕ, Icc a b ⊆ bcClosure d L D

theorem HasBCInterval.mono_right {d : ℕ} {a b b' : ℝ}
    (h : HasBCInterval d a b) (hb : b' ≤ b) : HasBCInterval d a b' := by
  obtain ⟨L, D, hI⟩ := h
  exact ⟨L, D, fun _ hx => hI ⟨hx.1, hx.2.trans hb⟩⟩

theorem HasBCInterval.theta_extension {s : ℕ} (hs : 0 < s)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (F : RGraph s W) {a v : ℝ} (hav : a ≤ v)
    (hI : HasBCInterval (s + 1) a v)
    (hoverlap : theta (s + 1) a F.lagrangian ≤ v) :
    HasBCInterval (s + 1) a (theta (s + 1) v F.lagrangian) := by
  obtain ⟨L, D, hI⟩ := hI
  exact ⟨_, _, theta_interval_extension hs F hav hI hoverlap⟩

theorem HasBCInterval.theta_iterate {s : ℕ} (hs : 0 < s)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (F : RGraph s W) {a v : ℝ} (hav : a ≤ v)
    (hI : HasBCInterval (s + 1) a v)
    (hoverlap : theta (s + 1) a F.lagrangian ≤ v) (n : ℕ) :
    HasBCInterval (s + 1) a ((fun b => theta (s + 1) b F.lagrangian)^[n] v) := by
  have hvu (k : ℕ) : v ≤ (fun b => theta (s + 1) b F.lagrangian)^[k] v := by
    simpa using monotone_theta_iterates (s + 1) v F.lagrangian (Nat.zero_le k)
  induction n with
  | zero => simpa using hI
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.theta_extension hs F (hav.trans (hvu n)) (hoverlap.trans (hvu n))

/-- Stop after finitely many steps, before the coefficient value. -/
theorem HasBCInterval.reach_below_coefficient {s : ℕ} (hs : 2 ≤ s)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (F : RGraph s W) {a v t : ℝ} (ha : 0 < a) (hav : a ≤ v)
    (hI : HasBCInterval (s + 1) a v)
    (hscale : a ≤ upsilon (s + 1) 0 * v)
    (hcap : F.lagrangian ≤ (8 / 5 : ℝ) * v)
    (ht : t < F.lagrangian) :
    ∃ w : ℝ, v ≤ w ∧ t ≤ w ∧ HasBCInterval (s + 1) a w := by
  by_cases htv : t ≤ v
  · exact ⟨v, le_rfl, htv, hI⟩
  have hvpos : 0 < v := ha.trans_le hav
  have hvc : v < F.lagrangian := (lt_of_not_ge htv).trans ht
  have hoverlap := (theta_strict_overlap (by omega : 3 ≤ s + 1)
    ha.le hvpos hscale hcap).le
  obtain ⟨n, hn⟩ := exists_theta_iterate_above (by omega : 2 ≤ s + 1)
    (show v ∈ Icc 0 F.lagrangian from ⟨hvpos.le, hvc.le⟩) ht
  have hvu : v ≤ (fun b => theta (s + 1) b F.lagrangian)^[n] v := by
    simpa using monotone_theta_iterates (s + 1) v F.lagrangian (Nat.zero_le n)
  exact ⟨_, hvu, hn.le, hI.theta_iterate (by omega) F hav hoverlap n⟩

/-- Process a fixed finite mesh of actual coefficient graphs. -/
theorem bcInterval_propagate_finite_mesh {s m : ℕ} (hs : 2 ≤ s)
    (W : Fin (m + 1) → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Nonempty (W i)] (F : ∀ i, RGraph s (W i))
    {a v₀ β : ℝ} (ha : 0 < a) (hav : a ≤ v₀)
    (hseed : HasBCInterval (s + 1) a v₀)
    (hscale : a ≤ upsilon (s + 1) 0 * v₀)
    (hfirst : (F 0).lagrangian ≤ v₀)
    (hpos : ∀ i, 0 < (F i).lagrangian)
    (hratio : ∀ i : Fin m,
      (F i.succ).lagrangian ≤ (31 / 20 : ℝ) * (F i.castSucc).lagrangian)
    (hlast : β < (F (Fin.last m)).lagrangian) :
    HasBCInterval (s + 1) a β := by
  have hp : 0 ≤ upsilon (s + 1) 0 := (upsilon_zero_pos (by omega)).le
  have hstate : ∀ i : Fin (m + 1),
      ∃ v : ℝ, v₀ ≤ v ∧ (31 / 32 : ℝ) * (F i).lagrangian ≤ v ∧
        HasBCInterval (s + 1) a v := by
    apply Fin.induction
    · exact ⟨v₀, le_rfl, by nlinarith [hpos 0], hseed⟩
    · intro i ih
      obtain ⟨v, hv, hvc, hI⟩ := ih
      have hscalev : a ≤ upsilon (s + 1) 0 * v :=
        hscale.trans (mul_le_mul_of_nonneg_left hv hp)
      have hcap : (F i.succ).lagrangian ≤ (8 / 5 : ℝ) * v := by
        have h := hratio i
        linarith
      have ht : (31 / 32 : ℝ) * (F i.succ).lagrangian < (F i.succ).lagrangian := by
        nlinarith [hpos i.succ]
      obtain ⟨w, hvw, htw, hIw⟩ := hI.reach_below_coefficient hs (F i.succ)
        ha (hav.trans hv) hscalev hcap ht
      exact ⟨w, hv.trans hvw, htw, hIw⟩
  obtain ⟨v, hv, hvc, hI⟩ := hstate (Fin.last m)
  have hscalev : a ≤ upsilon (s + 1) 0 * v :=
    hscale.trans (mul_le_mul_of_nonneg_left hv hp)
  have hcap : (F (Fin.last m)).lagrangian ≤ (8 / 5 : ℝ) * v := by
    nlinarith [hpos (Fin.last m)]
  obtain ⟨w, _, hβw, hIw⟩ := hI.reach_below_coefficient hs (F (Fin.last m))
    ha (hav.trans hv) hscalev hcap hlast
  exact hIw.mono_right hβw

end SingleTuran
