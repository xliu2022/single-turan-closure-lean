/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantAverage
public import SingleTuran.OrderedEdges

/-! # XOR expectation for actual product edges -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The ordered-edge construction with any row type of cardinality `r`. -/
theorem pi_edge_of_finite_rows {K : Type*} [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = r) (H : ∀ i, RGraph r (V i))
    (a : ∀ i, K → V i) (hinj : ∀ i, Function.Injective (a i))
    (hedge : ∀ i, Finset.univ.image (a i) ∈ (H i).edges) :
    Finset.univ.image (fun k i => a i k) ∈ (pi H).edges := by
  classical
  apply RGraph.mem_pi.mpr
  constructor
  · have hi : Function.Injective (fun k i => a i k) := by
      intro k l h
      exact hinj (Classical.choice ‹Nonempty ι›) (congrFun h _)
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, hcard]
  · intro i
    simpa only [Finset.image_image, Function.comp_def] using hedge i

/-- Every tuple of factor edges satisfies the bias-product lower bound.
This is the manuscript's XOR expectation calculation, proved from actual
product-edge bounds by averaging finite cyclic matchings. -/
theorem product_edge_bias_lower_bound [NeZero r]
    (H : ∀ i, RGraph r (V i)) (f : (∀ i, V i) → ℕ)
    (hbinary : ∀ x, f x ≤ 1) (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (M : ℕ) (hbound : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ≤ M)
    (e : ∀ i, Finset (V i)) (he : ∀ i, e i ∈ (H i).edges) :
    1 - 2 * (M : ℝ) / (r : ℝ) ≤
      ∏ i, (1 - 2 * (∑ v ∈ e i, ((g i v).val : ℝ)) / (r : ℝ)) := by
  classical
  let t : ∀ i, ZMod r ≃ e i := fun i => Fintype.equivOfCardEq (by
    rw [ZMod.card, Fintype.card_coe, (H i).uniform _ (he i)])
  let a : ∀ i, ZMod r → V i := fun i k => (t i k).val
  have hainj : ∀ i, Function.Injective (a i) := fun i =>
    Subtype.val_injective.comp (t i).injective
  have haimage (i : ι) : Finset.univ.image (a i) = e i := by
    ext v
    constructor
    · intro hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact (t i k).property
    · intro hv
      obtain ⟨k, hk⟩ := (t i).surjective ⟨v, hv⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩
  have hrows (shift : ι → ZMod r) :
      (∑ k : ZMod r, (∑ i, g i (a i (k + shift i))).val) ≤ M := by
    let b : ∀ i, ZMod r → V i := fun i k => a i (k + shift i)
    have hbinj : ∀ i, Function.Injective (b i) := by
      intro i k l hkl
      exact add_right_cancel (hainj i hkl)
    have hbimage (i : ι) : Finset.univ.image (b i) = e i := by
      rw [← haimage i]
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + shift i, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k - shift i, by simp [b]⟩
    have hbedge : Finset.univ.image (fun k i => b i k) ∈ (pi H).edges :=
      pi_edge_of_finite_rows (ZMod.card r) H b hbinj (fun i => hbimage i ▸ he i)
    have hwhole : Function.Injective (fun k i => b i k) := by
      intro k l hkl
      exact hbinj (Classical.choice ‹Nonempty ι›) (congrFun hkl _)
    have hsum : (∑ k : ZMod r, (∑ i, g i (b i k)).val) =
        ∑ x ∈ Finset.univ.image (fun k i => b i k), f x := by
      rw [Finset.sum_image (fun k _ l _ hkl => hwhole hkl)]
      apply Finset.sum_congr rfl
      intro k _
      rw [← hxor]
      exact ZMod.val_natCast_of_lt (by have hb := hbinary (fun i => b i k); omega)
    exact hsum ▸ hbound _ hbedge
  have hh := xor_product_lower_bound_of_row_bounds (fun i k => g i (a i k)) M hrows
  convert hh using 1
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  rw [← haimage i, Finset.sum_image (fun k _ l _ hkl => hainj i hkl)]

end SingleTuran
