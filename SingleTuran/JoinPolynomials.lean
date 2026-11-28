/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-! # Disjoint joins and polynomials supported on one part

The graphs are defined on one common ambient vertex type.  The disjointness
hypothesis concerns their actual edge supports, so isolated ambient vertices
do not affect either the construction or its exact polynomial identity.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def SupportedOn {r : ℕ} (H : RGraph r V) (A : Finset V) : Prop :=
  ∀ e ∈ H.edges, e ⊆ A

def DisjointEdgeSupports {a b : ℕ} (G : RGraph a V) (H : RGraph b V) : Prop :=
  ∀ e ∈ G.edges, ∀ f ∈ H.edges, Disjoint e f

theorem SupportedOn.disjointEdgeSupports {a b : ℕ} {G : RGraph a V} {H : RGraph b V}
    {A B : Finset V} (hG : SupportedOn G A) (hH : SupportedOn H B)
    (hAB : Disjoint A B) : DisjointEdgeSupports G H := by
  intro e he f hf
  exact hAB.mono (hG e he) (hH f hf)

def disjointJoin {a b : ℕ} (G : RGraph a V) (H : RGraph b V)
    (hsep : DisjointEdgeSupports G H) : RGraph (a + b) V where
  edges := (G.edges ×ˢ H.edges).image (fun ef => ef.1 ∪ ef.2)
  uniform := by
    intro e he
    obtain ⟨⟨g, h⟩, hgh, rfl⟩ := Finset.mem_image.mp he
    have hg := (Finset.mem_product.mp hgh).1
    have hh := (Finset.mem_product.mp hgh).2
    rw [Finset.card_union_of_disjoint (hsep g hg h hh), G.uniform g hg, H.uniform h hh]

@[simp] theorem mem_disjointJoin {a b : ℕ} {G : RGraph a V} {H : RGraph b V}
    {hsep : DisjointEdgeSupports G H} {e : Finset V} :
    e ∈ (disjointJoin G H hsep).edges ↔
      ∃ g ∈ G.edges, ∃ h ∈ H.edges, g ∪ h = e := by
  simp only [disjointJoin, Finset.mem_image, Finset.mem_product, Prod.exists]
  aesop

private theorem union_injOn_product {a b : ℕ} {G : RGraph a V} {H : RGraph b V}
    (hsep : DisjointEdgeSupports G H) :
    Set.InjOn (fun ef : Finset V × Finset V => ef.1 ∪ ef.2)
      (↑(G.edges ×ˢ H.edges) : Set (Finset V × Finset V)) := by
  intro p hp q hq hpq
  have hp' := Finset.mem_product.mp hp
  have hq' := Finset.mem_product.mp hq
  have hleft : ∀ {g g' h h' : Finset V},
      g ∈ G.edges → g' ∈ G.edges → h ∈ H.edges → h' ∈ H.edges →
      g ∪ h = g' ∪ h' → g ⊆ g' := by
    intro g g' h h' hg hg' hh hh' heq v hv
    have hvu : v ∈ g' ∪ h' := heq ▸ Finset.mem_union_left h hv
    rcases Finset.mem_union.mp hvu with hv' | hv'
    · exact hv'
    · exact False.elim (Finset.disjoint_left.mp (hsep g hg h' hh') hv hv')
  have hright : ∀ {g g' h h' : Finset V},
      g ∈ G.edges → g' ∈ G.edges → h ∈ H.edges → h' ∈ H.edges →
      g ∪ h = g' ∪ h' → h ⊆ h' := by
    intro g g' h h' hg hg' hh hh' heq v hv
    have hvu : v ∈ g' ∪ h' := heq ▸ Finset.mem_union_right g hv
    rcases Finset.mem_union.mp hvu with hv' | hv'
    · exact False.elim (Finset.disjoint_left.mp (hsep g' hg' h hh) hv' hv)
    · exact hv'
  apply Prod.ext
  · exact Finset.Subset.antisymm (hleft hp'.1 hq'.1 hp'.2 hq'.2 hpq)
      (hleft hq'.1 hp'.1 hq'.2 hp'.2 hpq.symm)
  · exact Finset.Subset.antisymm (hright hp'.1 hq'.1 hp'.2 hq'.2 hpq)
      (hright hq'.1 hp'.1 hq'.2 hp'.2 hpq.symm)

/-- Exact normalized polynomial of a disjoint join. -/
theorem polynomial_disjointJoin {a b : ℕ} (G : RGraph a V) (H : RGraph b V)
    (hsep : DisjointEdgeSupports G H) (x : V → ℝ) :
    (disjointJoin G H hsep).polynomial x =
      ((a + b).choose a : ℝ) * G.polynomial x * H.polynomial x := by
  have hsum : (∑ e ∈ (disjointJoin G H hsep).edges, ∏ v ∈ e, x v) =
      (∑ e ∈ G.edges, ∏ v ∈ e, x v) * (∑ f ∈ H.edges, ∏ v ∈ f, x v) := by
    change (∑ e ∈ (G.edges ×ˢ H.edges).image (fun ef => ef.1 ∪ ef.2), ∏ v ∈ e, x v) = _
    rw [Finset.sum_image (union_injOn_product hsep)]
    calc
      _ = ∑ ef ∈ G.edges ×ˢ H.edges, (∏ v ∈ ef.1, x v) * (∏ v ∈ ef.2, x v) := by
        apply Finset.sum_congr rfl
        intro ef hef
        exact Finset.prod_union (hsep ef.1 (Finset.mem_product.mp hef).1
          ef.2 (Finset.mem_product.mp hef).2)
      _ = _ := by
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
  have hnat : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have hfac : ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by exact_mod_cast hnat
  simp only [RGraph.polynomial, hsum]
  rw [← hfac]
  ring

/-- Change only the displayed uniformity using an equality of natural numbers. -/
def castUniformity {a b : ℕ} (hab : a = b) (H : RGraph a V) : RGraph b V where
  edges := H.edges
  uniform := fun e he => (H.uniform e he).trans hab

@[simp] theorem polynomial_castUniformity {a b : ℕ} (hab : a = b)
    (H : RGraph a V) (x : V → ℝ) :
    (castUniformity hab H).polynomial x = H.polynomial x := by
  subst b
  rfl

def completeOn (r : ℕ) (A : Finset V) : RGraph r V where
  edges := A.powersetCard r
  uniform := fun _ he => (Finset.mem_powersetCard.mp he).2

@[simp] theorem mem_completeOn {r : ℕ} {A e : Finset V} :
    e ∈ (completeOn r A).edges ↔ e ⊆ A ∧ e.card = r := Finset.mem_powersetCard

theorem completeOn_supported (r : ℕ) (A : Finset V) : SupportedOn (completeOn r A) A :=
  fun _ he => (mem_completeOn.mp he).1

def partMass (A : Finset V) (x : V → ℝ) : ℝ := ∑ v ∈ A, x v

theorem partMass_nonneg (A : Finset V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ partMass A x := Finset.sum_nonneg (fun v _ => hx v)

def restrictWeight (A : Finset V) (x : V → ℝ) : V → ℝ :=
  fun v => if v ∈ A then x v else 0

theorem restrictWeight_nonneg (A : Finset V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    ∀ v, 0 ≤ restrictWeight A x v := by
  intro v
  unfold restrictWeight
  split_ifs <;> simp_all

theorem polynomial_restrictWeight {r : ℕ} {H : RGraph r V} {A : Finset V}
    (hH : SupportedOn H A) (x : V → ℝ) : H.polynomial (restrictWeight A x) = H.polynomial x := by
  unfold RGraph.polynomial
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.prod_congr rfl
  intro v hv
  simp [restrictWeight, hH e he hv]

section Finite

variable [Fintype V]

@[simp] theorem sum_restrictWeight (A : Finset V) (x : V → ℝ) :
    (∑ v, restrictWeight A x v) = partMass A x := by
  simp [restrictWeight, partMass]

theorem polynomial_le_partMass_pow {r : ℕ} {H : RGraph r V} {A : Finset V}
    (hH : SupportedOn H A) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.polynomial x ≤ partMass A x ^ r := by
  have h := H.polynomial_le_sum_pow (restrictWeight_nonneg A hx)
  simpa only [polynomial_restrictWeight hH, sum_restrictWeight] using h

theorem polynomial_completeOn_le (r : ℕ) (A : Finset V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) :
    (completeOn r A).polynomial x ≤ partMass A x ^ r :=
  polynomial_le_partMass_pow (completeOn_supported r A) hx

theorem polynomial_le_partMass_pow_lagrangian {r : ℕ} {H : RGraph r V} {A : Finset V}
    (hH : SupportedOn H A) (hr : 0 < r) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.polynomial x ≤ partMass A x ^ r * H.lagrangian := by
  have h := H.polynomial_le_mass_pow_lagrangian hr (restrictWeight_nonneg A hx)
  simpa only [polynomial_restrictWeight hH, sum_restrictWeight] using h

end Finite

end SingleTuran
