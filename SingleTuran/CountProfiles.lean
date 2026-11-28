/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.JoinPolynomials
public import SingleTuran.Profile

/-! # Profiles of actual two-part hypergraphs

An edge is assigned to its layer by the number of its vertices in `A`.
The trace of this layer on `A`, joined with all possible complementary
vertices, contains the layer.  The resulting polynomial bound supplies
both the binomial profile bound and its trace-Lagrangian refinement.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {V : Type*} [DecidableEq V] {r : ℕ}

def countLayer (H : RGraph r V) (A : Finset V) (d : ℕ) : RGraph r V where
  edges := H.edges.filter (fun e => (e ∩ A).card = d)
  uniform := fun e he => H.uniform e (Finset.mem_filter.mp he).1

@[simp] theorem mem_countLayer {H : RGraph r V} {A e : Finset V} {d : ℕ} :
    e ∈ (countLayer H A d).edges ↔ e ∈ H.edges ∧ (e ∩ A).card = d :=
  Finset.mem_filter

def partTrace (H : RGraph r V) (A : Finset V) (d : ℕ) : RGraph d V where
  edges := (countLayer H A d).edges.image (fun e => e ∩ A)
  uniform := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    exact (mem_countLayer.mp he).2

@[simp] theorem mem_partTrace {H : RGraph r V} {A f : Finset V} {d : ℕ} :
    f ∈ (partTrace H A d).edges ↔
      ∃ e ∈ H.edges, (e ∩ A).card = d ∧ e ∩ A = f := by
  simp only [partTrace, Finset.mem_image, mem_countLayer]
  aesop

theorem partTrace_supported (H : RGraph r V) (A : Finset V) (d : ℕ) :
    SupportedOn (partTrace H A d) A := by
  intro f hf
  obtain ⟨e, _, _, rfl⟩ := mem_partTrace.mp hf
  exact Finset.inter_subset_right

@[simp] theorem partTrace_full (H : RGraph r V) (A : Finset V) :
    partTrace H A r = H.induce A := by
  apply RGraph.ext
  ext f
  rw [mem_partTrace, RGraph.mem_induce]
  constructor
  · rintro ⟨e, he, hcard, rfl⟩
    have heq : e ∩ A = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [hcard, H.uniform e he])
    exact ⟨heq.symm ▸ he, Finset.inter_subset_right⟩
  · rintro ⟨hf, hA⟩
    refine ⟨f, hf, ?_, Finset.inter_eq_left.mpr hA⟩
    rw [Finset.inter_eq_left.mpr hA, H.uniform f hf]

theorem polynomial_eq_sum_countLayers (H : RGraph r V) (A : Finset V)
    (J : Finset ℕ) (hcounts : ∀ e ∈ H.edges, (e ∩ A).card ∈ J) (x : V → ℝ) :
    H.polynomial x = ∑ d ∈ J, (countLayer H A d).polynomial x := by
  simp only [RGraph.polynomial, countLayer, ← Finset.mul_sum]
  congr 1
  exact (Finset.sum_fiberwise_of_maps_to hcounts (fun e => ∏ v ∈ e, x v)).symm

section Finite

variable [Fintype V]

theorem partMass_add_compl (A : Finset V) (x : V → ℝ) :
    partMass A x + partMass Aᶜ x = ∑ v, x v :=
  Finset.sum_add_sum_compl A x

theorem partMass_mem_unitInterval (A : Finset V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) : partMass A x ∈ Set.Icc (0 : ℝ) 1 := by
  have hA := partMass_nonneg A hx.1
  have hB := partMass_nonneg Aᶜ hx.1
  have hsum := partMass_add_compl A x
  rw [hx.2] at hsum
  exact ⟨hA, by linarith⟩

theorem partMass_compl (A : Finset V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) : partMass Aᶜ x = 1 - partMass A x := by
  have h := partMass_add_compl A x
  rw [hx.2] at h
  linarith

private theorem trace_compl_disjoint (H : RGraph r V) (A : Finset V) (d : ℕ) :
    DisjointEdgeSupports (partTrace H A d) (completeOn (r - d) Aᶜ) := by
  apply SupportedOn.disjointEdgeSupports (partTrace_supported H A d)
    (completeOn_supported (r - d) Aᶜ)
  exact Finset.disjoint_left.mpr (by intro v hv hv'; exact Finset.mem_compl.mp hv' hv)

private theorem layer_subset_join (H : RGraph r V) (A : Finset V) (d : ℕ)
    (hd : d ≤ r) :
    (countLayer H A d).edges ⊆
      (disjointJoin (partTrace H A d) (completeOn (r - d) Aᶜ)
        (trace_compl_disjoint H A d)).edges := by
  intro e he
  have heH := (mem_countLayer.mp he).1
  have heA := (mem_countLayer.mp he).2
  apply mem_disjointJoin.mpr
  refine ⟨e ∩ A, mem_partTrace.mpr ⟨e, heH, heA, rfl⟩, e \ A, ?_, ?_⟩
  · apply mem_completeOn.mpr
    constructor
    · intro v hv
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
    · have hc := Finset.card_inter_add_card_sdiff e A
      rw [heA, H.uniform e heH] at hc
      omega
  · rw [Finset.union_comm]
    exact Finset.sdiff_union_inter e A

theorem polynomial_countLayer_le_product (H : RGraph r V) (A : Finset V) (d : ℕ)
    (hd : d ≤ r) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (countLayer H A d).polynomial x ≤
      (r.choose d : ℝ) * (partTrace H A d).polynomial x *
        (completeOn (r - d) Aᶜ).polynomial x := by
  have hcast : d + (r - d) = r := by omega
  let K := disjointJoin (partTrace H A d) (completeOn (r - d) Aᶜ)
    (trace_compl_disjoint H A d)
  have hbound : (countLayer H A d).polynomial x ≤ (castUniformity hcast K).polynomial x :=
    RGraph.polynomial_mono (layer_subset_join H A d hd) hx
  rw [polynomial_castUniformity] at hbound
  dsimp [K] at hbound
  rw [polynomial_disjointJoin, hcast] at hbound
  exact hbound

theorem polynomial_countLayer_le_masses (H : RGraph r V) (A : Finset V) (d : ℕ)
    (hd : d ≤ r) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (countLayer H A d).polynomial x ≤
      (r.choose d : ℝ) * partMass A x ^ d * partMass Aᶜ x ^ (r - d) := by
  have hA := polynomial_le_partMass_pow (partTrace_supported H A d) hx
  have hB := polynomial_completeOn_le (r - d) Aᶜ hx
  have hmul := mul_le_mul hA hB ((completeOn (r - d) Aᶜ).polynomial_nonneg hx)
    (pow_nonneg (partMass_nonneg A hx) d)
  have hc := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (r.choose d))
  calc
    _ ≤ (r.choose d : ℝ) * (partTrace H A d).polynomial x *
        (completeOn (r - d) Aᶜ).polynomial x :=
      polynomial_countLayer_le_product H A d hd hx
    _ ≤ _ := by simpa only [mul_assoc] using hc

theorem polynomial_countLayer_le_trace_masses (H : RGraph r V) (A : Finset V) (d : ℕ)
    (hd0 : 0 < d) (hd : d ≤ r) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (countLayer H A d).polynomial x ≤
      (partTrace H A d).lagrangian * (r.choose d : ℝ) *
        partMass A x ^ d * partMass Aᶜ x ^ (r - d) := by
  have hA := polynomial_le_partMass_pow_lagrangian (partTrace_supported H A d) hd0 hx
  have hB := polynomial_completeOn_le (r - d) Aᶜ hx
  have hmul := mul_le_mul hA hB ((completeOn (r - d) Aᶜ).polynomial_nonneg hx)
    (mul_nonneg (pow_nonneg (partMass_nonneg A hx) d) (partTrace H A d).lagrangian_nonneg)
  have hc := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (r.choose d))
  calc
    _ ≤ (r.choose d : ℝ) * (partTrace H A d).polynomial x *
        (completeOn (r - d) Aᶜ).polynomial x :=
      polynomial_countLayer_le_product H A d hd hx
    _ = (r.choose d : ℝ) * ((partTrace H A d).polynomial x *
        (completeOn (r - d) Aᶜ).polynomial x) := by ring
    _ ≤ (r.choose d : ℝ) * (partMass A x ^ d * (partTrace H A d).lagrangian *
        partMass Aᶜ x ^ (r - d)) := hc
    _ = _ := by ring

/-- The counts-in-`J` condition bounds the actual graph polynomial by the
binomial profile at the mass of `A`. -/
theorem polynomial_le_countProfile (H : RGraph r V) (A : Finset V) (J : Finset ℕ)
    (hcounts : ∀ e ∈ H.edges, (e ∩ A).card ∈ J)
    (hJ : ∀ d ∈ J, d ≤ r) {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    H.polynomial x ≤ profilePolynomial r J (fun _ => 1) (partMass A x) := by
  rw [polynomial_eq_sum_countLayers H A J hcounts]
  unfold profilePolynomial
  apply Finset.sum_le_sum
  intro d hd
  simpa only [one_mul, binomialWeight, partMass_compl A hx] using
    polynomial_countLayer_le_masses H A d (hJ d hd) hx.1

/-- The refinement retains the actual Lagrangian of each trace. -/
theorem polynomial_le_traceProfile (H : RGraph r V) (A : Finset V) (J : Finset ℕ)
    (hcounts : ∀ e ∈ H.edges, (e ∩ A).card ∈ J)
    (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r) {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    H.polynomial x ≤
      profilePolynomial r J (fun d => (partTrace H A d).lagrangian) (partMass A x) := by
  rw [polynomial_eq_sum_countLayers H A J hcounts]
  unfold profilePolynomial
  apply Finset.sum_le_sum
  intro d hd
  simpa only [binomialWeight, partMass_compl A hx, mul_assoc] using
    polynomial_countLayer_le_trace_masses H A d (hJ d hd).1 (hJ d hd).2 hx.1

theorem lagrangian_le_kappa (H : RGraph r V) (A : Finset V) (J : Finset ℕ)
    (hcounts : ∀ e ∈ H.edges, (e ∩ A).card ∈ J)
    (hJ : ∀ d ∈ J, d ≤ r) : H.lagrangian ≤ kappa r J := by
  cases isEmpty_or_nonempty V
  · rw [H.lagrangian_of_isEmpty]
    exact (kappa_mem_unitInterval r J hJ).1
  · apply H.lagrangian_le
    intro x hx
    exact (polynomial_le_countProfile H A J hcounts hJ hx).trans
      (profilePolynomial_le_maximum r J (fun _ => 1) (partMass_mem_unitInterval A hx))

theorem lagrangian_le_traceProfileMaximum (H : RGraph r V) (A : Finset V) (J : Finset ℕ)
    (hcounts : ∀ e ∈ H.edges, (e ∩ A).card ∈ J)
    (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r) :
    H.lagrangian ≤ profileMaximum r J (fun d => (partTrace H A d).lagrangian) := by
  cases isEmpty_or_nonempty V
  · rw [H.lagrangian_of_isEmpty]
    exact profileMaximum_nonneg (by intro d _; exact RGraph.lagrangian_nonneg _)
  · apply H.lagrangian_le
    intro x hx
    exact (polynomial_le_traceProfile H A J hcounts hJ hx).trans
      (profilePolynomial_le_maximum r J _ (partMass_mem_unitInterval A hx))

theorem lagrangian_le_profileMaximum_of_trace (H : RGraph r V) (A : Finset V)
    (J : Finset ℕ) (b : ℕ → ℝ)
    (hcounts : ∀ e ∈ H.edges, (e ∩ A).card ∈ J)
    (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r)
    (hb : ∀ d ∈ J, (partTrace H A d).lagrangian ≤ b d) :
    H.lagrangian ≤ profileMaximum r J b :=
  (lagrangian_le_traceProfileMaximum H A J hcounts hJ).trans (profileMaximum_mono hb)

end Finite

end SingleTuran
