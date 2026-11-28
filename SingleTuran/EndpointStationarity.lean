/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Group Euler equations at a maximizing hypergraph weighting

A mass-preserving multiplicative perturbation proves the required first
order equations even when some vertex weights vanish. Thus no unproved
Lagrange-multiplier principle or positive-interior assumption is needed.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Set Finset Filter SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

def groupMass (p : V → Prop) [DecidablePred p] (x : V → ℝ) : ℝ :=
  ∑ v ∈ univ.filter p, x v

def groupScale (p : V → Prop) [DecidablePred p] (a b : ℝ) (x : V → ℝ) : V → ℝ :=
  fun v => (if p v then a else b)*x v

omit [Fintype V] [DecidableEq V] in
theorem groupScale_nonneg (p : V → Prop) [DecidablePred p] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    ∀ v, 0 ≤ groupScale p a b x v := by
  intro v
  dsimp [groupScale]
  split_ifs <;> exact mul_nonneg (by assumption) (hx v)

omit [DecidableEq V] in
theorem sum_groupScale (p : V → Prop) [DecidablePred p] (a b : ℝ) (x : V → ℝ) :
    (∑ v, groupScale p a b x v) =
      a*groupMass p x + b*((∑ v, x v)-groupMass p x) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset V)) p x
  unfold groupScale groupMass
  simp_rw [ite_mul]
  rw [sum_ite, ← mul_sum, ← mul_sum]
  rw [← hsplit]
  ring

omit [Fintype V] in
theorem polynomial_groupScale {r d : ℕ} (H : RGraph r V)
    (p : V → Prop) [DecidablePred p]
    (hcount : ∀ e ∈ H.edges, (e.filter p).card=d) (a b : ℝ) (x : V → ℝ) :
    H.polynomial (groupScale p a b x) = a^d*b^(r-d)*H.polynomial x := by
  have hterm (e : Finset V) (he : e ∈ H.edges) :
      (∏ v ∈ e, groupScale p a b x v) = a^d*b^(r-d)*(∏ v ∈ e, x v) := by
    have hc : (e.filter (fun v => ¬p v)).card=r-d := by
      have h := card_filter_add_card_filter_not (s := e) p
      rw [hcount e he, H.uniform e he] at h
      omega
    simp only [groupScale, prod_mul_distrib, prod_ite, prod_const, hcount e he, hc]
  unfold RGraph.polynomial
  rw [sum_congr rfl hterm, ← mul_sum]
  ring

private theorem group_monomial_derivative (r d : ℕ) (hd : d ≤ r) (S P : ℝ) :
    HasDerivAt (fun t : ℝ => (1+t*((r:ℝ)-S))^d*(1-t*S)^(r-d)*P)
      ((r:ℝ)*((d:ℝ)-S)*P) 0 := by
  have hA : HasDerivAt (fun t : ℝ => 1+t*((r:ℝ)-S)) ((r:ℝ)-S) 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).mul_const ((r:ℝ)-S)) using 1 <;> simp <;> rfl
  have hB : HasDerivAt (fun t : ℝ => 1-t*S) (-S) 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).mul_const S) using 1 <;> simp <;> rfl
  convert ((hA.fun_pow d).mul (hB.fun_pow (r-d))).mul_const P using 1
  simp only [zero_mul, add_zero, sub_zero, one_pow, mul_one]
  rw [Nat.cast_sub hd]
  ring

/-- The group form of Euler's identity at a global maximum of two edge
families. Each family has a fixed number of vertices in the chosen group. -/
theorem maximizing_group_euler {r d₁ d₂ : ℕ} (hr : 0 < r)
    (G H : RGraph r V) (p : V → Prop) [DecidablePred p]
    (hd₁ : d₁ ≤ r) (hd₂ : d₂ ≤ r)
    (hcountG : ∀ e ∈ G.edges, (e.filter p).card=d₁)
    (hcountH : ∀ e ∈ H.edges, (e.filter p).card=d₂)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (hsum : (∑ v, x v)=(r:ℝ))
    (hmax : ∀ z : V → ℝ, (∀ v, 0 ≤ z v) → (∑ v, z v)=(r:ℝ) →
      G.polynomial z+H.polynomial z ≤ G.polynomial x+H.polynomial x) :
    groupMass p x*(G.polynomial x+H.polynomial x) =
      (d₁:ℝ)*G.polynomial x+(d₂:ℝ)*H.polynomial x := by
  let S := groupMass p x
  let A : ℝ → ℝ := fun t => 1+t*((r:ℝ)-S)
  let B : ℝ → ℝ := fun t => 1-t*S
  let f : ℝ → ℝ := fun t => (A t)^d₁*(B t)^(r-d₁)*G.polynomial x +
    (A t)^d₂*(B t)^(r-d₂)*H.polynomial x
  have hA : ContinuousAt A 0 := by dsimp [A]; fun_prop
  have hB : ContinuousAt B 0 := by dsimp [B]; fun_prop
  have hApos : ∀ᶠ t : ℝ in 𝓝 0, 0 < A t :=
    hA.eventually (isOpen_Ioi.mem_nhds (show A 0 ∈ Ioi (0:ℝ) by norm_num [A]))
  have hBpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < B t :=
    hB.eventually (isOpen_Ioi.mem_nhds (show B 0 ∈ Ioi (0:ℝ) by norm_num [B]))
  have hlocal : IsLocalMax f 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, f t ≤ f 0
    filter_upwards [hApos, hBpos] with t htA htB
    have htotal : (∑ v, groupScale p (A t) (B t) x v)=(r:ℝ) := by
      rw [sum_groupScale, hsum]
      dsimp [A, B, S]
      ring
    have h := hmax (groupScale p (A t) (B t) x)
      (groupScale_nonneg p htA.le htB.le hx) htotal
    rw [polynomial_groupScale G p hcountG, polynomial_groupScale H p hcountH] at h
    simpa [f, A, B] using h
  have hderiv := (group_monomial_derivative r d₁ hd₁ S (G.polynomial x)).add
    (group_monomial_derivative r d₂ hd₂ S (H.polynomial x))
  have heq := hlocal.hasDerivAt_eq_zero hderiv
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hfactor : (r:ℝ)*(S*(G.polynomial x+H.polynomial x)-
      ((d₁:ℝ)*G.polynomial x+(d₂:ℝ)*H.polynomial x))=0 := by nlinarith only [heq]
  have h := (mul_eq_zero.mp hfactor).resolve_left hr'
  exact sub_eq_zero.mp h

end SingleTuran.Endpoint
