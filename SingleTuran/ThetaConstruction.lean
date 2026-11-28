/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.Cone
public import SingleTuran.ThetaAnalysis
public import SingleSpectrum.Lagrangian.Sampling

/-! # A finite hypergraph realizing the two-parameter transfer

The new vertex is `none`; product vertices are `some (v,u)`. Internal edges
project to `G` in the first coordinate, while anchored edges project to `F`
in the second coordinate.  The exact polynomial identity is proved before
maximizing, and independent product weights attain the bound.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {s : ℕ} {V W : Type*}
  [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def thetaGraph (G : RGraph (s + 1) V) (F : RGraph s W) :
    RGraph (s + 1) (Option (V × W)) :=
  edgeUnion (liftSome (G.samplePullback Prod.fst))
    (addAnchor (F.samplePullback Prod.snd))

theorem polynomial_thetaGraph (G : RGraph (s + 1) V) (F : RGraph s W)
    (w : Option (V × W) → ℝ) :
    (thetaGraph G F).polynomial w =
      G.polynomial (pushWeight Prod.fst (fun v => w (some v))) +
        (s + 1 : ℕ) * w none *
          F.polynomial (pushWeight Prod.snd (fun v => w (some v))) := by
  rw [thetaGraph, polynomial_edgeUnion _ _ (liftSome_disjoint_addAnchor _ _),
    polynomial_liftSome, polynomial_addAnchor, polynomial_samplePullback,
    polynomial_samplePullback]

theorem polynomial_thetaGraph_le (G : RGraph (s + 1) V) (F : RGraph s W)
    (hs : 0 < s) {w : Option (V × W) → ℝ}
    (hw : w ∈ probabilitySimplex (Option (V × W))) :
    (thetaGraph G F).polynomial w ≤ theta (s + 1) G.lagrangian F.lagrangian := by
  let x := ∑ v : V × W, w (some v)
  have hx0 : 0 ≤ x := Finset.sum_nonneg (fun _ _ => hw.1 _)
  have hsum : w none + x = 1 := by
    simpa only [Fintype.sum_option] using hw.2
  have hx1 : x ≤ 1 := by linarith [hw.1 none]
  have hnone : w none = 1 - x := by linarith
  have hG := G.polynomial_le_mass_pow_lagrangian (by omega)
    (pushWeight_nonneg Prod.fst (fun v => hw.1 (some v)))
  have hF := F.polynomial_le_mass_pow_lagrangian hs
    (pushWeight_nonneg Prod.snd (fun v => hw.1 (some v)))
  rw [sum_pushWeight] at hG hF
  change _ ≤ x ^ (s + 1) * G.lagrangian at hG
  change _ ≤ x ^ s * F.lagrangian at hF
  have hnon : 0 ≤ ((s + 1 : ℕ) : ℝ) * w none :=
    mul_nonneg (Nat.cast_nonneg _) (hw.1 _)
  have h := add_le_add hG (mul_le_mul_of_nonneg_left hF hnon)
  rw [polynomial_thetaGraph]
  refine h.trans ?_
  convert thetaObjective_le_theta (s + 1) G.lagrangian F.lagrangian ⟨hx0, hx1⟩ using 1
  simp only [thetaObjective, Nat.add_sub_cancel, hnone]
  ring

def thetaWeight (x : ℝ) (p : V → ℝ) (q : W → ℝ) : Option (V × W) → ℝ
  | none => 1 - x
  | some (v, u) => x * p v * q u

theorem thetaWeight_mem_simplex {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {p : V → ℝ} {q : W → ℝ}
    (hp : p ∈ probabilitySimplex V) (hq : q ∈ probabilitySimplex W) :
    thetaWeight x p q ∈ probabilitySimplex (Option (V × W)) := by
  constructor
  · intro v
    cases v with
    | none => exact sub_nonneg.mpr hx.2
    | some v => exact mul_nonneg (mul_nonneg hx.1 (hp.1 v.1)) (hq.1 v.2)
  · rw [Fintype.sum_option]
    change (1 - x) + (∑ v : V × W, x * p v.1 * q v.2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hq.2, mul_one]
    rw [← Finset.mul_sum, hp.2, mul_one]
    ring

theorem pushWeight_fst_tensor (x : ℝ) (p : V → ℝ) {q : W → ℝ}
    (hq : ∑ u, q u = 1) :
    pushWeight Prod.fst (fun v : V × W => x * p v.1 * q v.2) = fun v => x * p v := by
  ext v
  simp [pushWeight, Finset.sum_filter, Fintype.sum_prod_type, ← Finset.mul_sum, hq]

theorem pushWeight_snd_tensor (x : ℝ) {p : V → ℝ} (q : W → ℝ)
    (hp : ∑ v, p v = 1) :
    pushWeight Prod.snd (fun v : V × W => x * p v.1 * q v.2) = fun u => x * q u := by
  ext u
  simp [pushWeight, Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_mul,
    ← Finset.mul_sum, hp]

theorem polynomial_thetaGraph_tensor (G : RGraph (s + 1) V) (F : RGraph s W)
    (x : ℝ) {p : V → ℝ} {q : W → ℝ}
    (hp : ∑ v, p v = 1) (hq : ∑ u, q u = 1) :
    (thetaGraph G F).polynomial (thetaWeight x p q) =
      thetaObjective (s + 1) (G.polynomial p) (F.polynomial q) x := by
  rw [polynomial_thetaGraph]
  change G.polynomial (pushWeight Prod.fst (fun v => x * p v.1 * q v.2)) +
    ((s + 1 : ℕ) : ℝ) * (1 - x) *
      F.polynomial (pushWeight Prod.snd (fun v => x * p v.1 * q v.2)) = _
  rw [pushWeight_fst_tensor x p hq, pushWeight_snd_tensor x q hp,
    G.polynomial_mul, F.polynomial_mul]
  simp only [thetaObjective, Nat.add_sub_cancel]
  ring

/-- The exact Lagrangian identity for the actual finite construction.
Nonempty vertex types make the optimal marginal weights well-defined;
all templates used in the main proof have edges and satisfy this condition. -/
theorem lagrangian_thetaGraph [Nonempty V] [Nonempty W]
    (G : RGraph (s + 1) V) (F : RGraph s W) (hs : 0 < s) :
    (thetaGraph G F).lagrangian = theta (s + 1) G.lagrangian F.lagrangian := by
  apply le_antisymm
  · exact (thetaGraph G F).lagrangian_le (fun w hw => polynomial_thetaGraph_le G F hs hw)
  · obtain ⟨p, hp, hGp⟩ := G.exists_optimal
    obtain ⟨q, hq, hFq⟩ := F.exists_optimal
    obtain ⟨x, hx, hmax⟩ := theta_maximum_exists (s + 1) G.lagrangian F.lagrangian
    have hw := thetaWeight_mem_simplex hx hp hq
    have hpoly := polynomial_thetaGraph_tensor G F x hp.2 hq.2
    rw [hGp, hFq, ← hmax] at hpoly
    rw [← hpoly]
    exact (thetaGraph G F).polynomial_le_lagrangian hw

end SingleTuran
