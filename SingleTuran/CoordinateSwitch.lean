/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.OrderedEdges
public import SingleTuran.CoordinateRectangles

/-! # The rectangle identity from switches in product edges -/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Rows of a collection of factor-edge enumerations. -/
def edgeRow (a : ∀ i, Fin r → V i) (k : Fin r) : ∀ i, V i := fun i => a i k

/-- Switch two rows in a single coordinate. -/
def switchCoordinate (a : ∀ i, Fin r → V i) (i : ι) (u v : Fin r) :
    ∀ j, Fin r → V j :=
  Function.update a i (fun k => a i (Equiv.swap u v k))

theorem switchCoordinate_injective (a : ∀ i, Fin r → V i)
    (ha : ∀ i, Function.Injective (a i)) (i : ι) (u v : Fin r) :
    ∀ j, Function.Injective (switchCoordinate a i u v j) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [switchCoordinate, Function.update_self, Function.comp_def] using
      (ha i).comp (Equiv.swap u v).injective
  · simpa [switchCoordinate, hji] using ha j

theorem switchCoordinate_image (a : ∀ i, Fin r → V i) (i : ι) (u v : Fin r)
    (j : ι) :
    Finset.univ.image (switchCoordinate a i u v j) = Finset.univ.image (a j) := by
  classical
  by_cases hji : j = i
  · subst j
    ext x
    simp only [switchCoordinate, Function.update_self, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨Equiv.swap u v k, hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨l, hl⟩ := (Equiv.swap u v).surjective k
      exact ⟨l, by rw [hl]; exact hk⟩
  · simp [switchCoordinate, hji]

theorem switchCoordinate_row_left (a : ∀ i, Fin r → V i) (i : ι) (u v : Fin r) :
    edgeRow (switchCoordinate a i u v) u = Function.update (edgeRow a u) i (a i v) := by
  funext j
  by_cases hji : j = i
  · subst j; simp [edgeRow, switchCoordinate]
  · simp [edgeRow, switchCoordinate, hji]

theorem switchCoordinate_row_right (a : ∀ i, Fin r → V i) (i : ι) (u v : Fin r) :
    edgeRow (switchCoordinate a i u v) v = Function.update (edgeRow a v) i (a i u) := by
  funext j
  by_cases hji : j = i
  · subst j; simp [edgeRow, switchCoordinate]
  · simp [edgeRow, switchCoordinate, hji]

theorem switchCoordinate_row_other (a : ∀ i, Fin r → V i) (i : ι) (u v k : Fin r)
    (hku : k ≠ u) (hkv : k ≠ v) :
    edgeRow (switchCoordinate a i u v) k = edgeRow a k := by
  funext j
  by_cases hji : j = i
  · subst j; simp [edgeRow, switchCoordinate, Equiv.swap_apply_of_ne_of_ne hku hkv]
  · simp [edgeRow, switchCoordinate, hji]

theorem sum_two_positions {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommMonoid G] (f : A → G) {u v : A} (huv : u ≠ v) :
    ∑ k, f k = f u + f v + ∑ k ∈ (Finset.univ.erase u).erase v, f k := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]
  rw [← Finset.add_sum_erase (Finset.univ.erase u) f
    (show v ∈ Finset.univ.erase u by simp [Ne.symm huv])]
  exact (add_assoc _ _ _).symm

/-- Edge sums are invariant under switching two positions of one factor. -/
def SwitchInvariant {G : Type*} [AddCommMonoid G]
    (H : ∀ i, RGraph r (V i)) (f : (∀ i, V i) → G) : Prop :=
  ∀ (a : ∀ i, Fin r → V i),
    (∀ i, Function.Injective (a i)) →
    (∀ i, Finset.univ.image (a i) ∈ (H i).edges) →
    ∀ i u v,
      (∑ k, f (edgeRow a k)) = ∑ k, f (edgeRow (switchCoordinate a i u v) k)

theorem rectangle_of_switch {G : Type*} [AddCommGroup G]
    (H : ∀ i, RGraph r (V i)) (f : (∀ i, V i) → G)
    (hf : SwitchInvariant H f) (hr : 2 ≤ r)
    (hH : ∀ i, (H i).TwoCovered) (i : ι)
    (x y : ∀ j, V j) (hxy : ∀ j, x j ≠ y j) :
    f x + f y =
      f (Function.update x i (y i)) + f (Function.update y i (x i)) := by
  classical
  choose a hinj hedge hzero hone using fun j => exists_enumeration_pair hr (hH j) (hxy j)
  let u : Fin r := ⟨0, by omega⟩
  let v : Fin r := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  have hrowzero : edgeRow a u = x := funext hzero
  have hrowone : edgeRow a v = y := funext hone
  have h := hf a hinj hedge i u v
  have htail :
      (∑ k ∈ (Finset.univ.erase u).erase v, f (edgeRow (switchCoordinate a i u v) k)) =
      ∑ k ∈ (Finset.univ.erase u).erase v, f (edgeRow a k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [switchCoordinate_row_other a i u v k
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
  rw [sum_two_positions _ huv, sum_two_positions _ huv, htail] at h
  have hp := add_right_cancel h
  rw [switchCoordinate_row_left, switchCoordinate_row_right, hrowzero, hrowone] at hp
  simpa only [u, v, hzero, hone] using hp

/-- A third tuple removes the requirement that two tuples differ in all
coordinates.  This is the combinatorial-to-algebraic step of Lemma 2.2. -/
theorem coordinateRectangles_of_switchInvariant {G : Type*} [AddCommGroup G]
    (H : ∀ i, RGraph r (V i)) (f : (∀ i, V i) → G)
    (hf : SwitchInvariant H f) (hr : 2 ≤ r)
    (hH : ∀ i, (H i).TwoCovered) (hcard : ∀ i, 3 ≤ Fintype.card (V i)) :
    CoordinateRectangles f := by
  classical
  intro i x y a b
  by_cases hab : a = b
  · subst b; rfl
  have hsep (x y : ∀ j, V j) (hxy : ∀ j, j ≠ i → x j ≠ y j) :
      f (Function.update x i a) - f (Function.update x i b) =
        f (Function.update y i a) - f (Function.update y i b) := by
    have hd : ∀ j, Function.update x i a j ≠ Function.update y i b j := by
      intro j
      by_cases hji : j = i
      · subst j; simpa using hab
      · simpa [hji] using hxy j hji
    have h := rectangle_of_switch H f hf hr hH i
      (Function.update x i a) (Function.update y i b) hd
    simp only [Function.update_self, Function.update_idem] at h
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm] using h
  choose z hz₁ hz₂ using fun j => exists_ne_two (hcard j) (x j) (y j)
  have hxz := hsep x z (fun j _ => (hz₁ j).symm)
  have hyz := hsep y z (fun j _ => (hz₂ j).symm)
  have h := sub_eq_sub_iff_add_eq_add.mp (hxz.trans hyz.symm)
  simpa only [add_comm] using h

end SingleTuran
