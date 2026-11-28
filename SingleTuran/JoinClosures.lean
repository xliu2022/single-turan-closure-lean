/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CollisionClasses
public import SingleTuran.AnchorLagrangian

/-! # Joins and anchors act on bounded-collision closures -/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum SingleSpectrum.RGraph
open scoped Topology

theorem join_mem_bcClosure {a b L₁ L₂ D₁ D₂ : ℕ} (ha : 0 < a) (hb : 0 < b)
    {x y : ℝ} (hx : x ∈ bcClosure a L₁ D₁) (hy : y ∈ bcClosure b L₂ D₂) :
    (alpha (a + b) / (alpha a * alpha b)) * x * y ∈
      bcClosure (a + b) (L₁ + L₂) (max D₁ D₂) := by
  obtain ⟨n, G, hG, hlimG⟩ := exists_bc_sequence hx
  obtain ⟨m, H, hH, hlimH⟩ := exists_bc_sequence hy
  have hlim : Tendsto (fun k => (sumJoin (G k) (H k)).lagrangian) atTop
      (𝓝 ((alpha (a + b) / (alpha a * alpha b)) * x * y)) := by
    simp_rw [lagrangian_sumJoin _ _ ha hb]
    exact (tendsto_const_nhds.mul hlimG).mul hlimH
  apply (isClosed_bcClosure _ _ _).mem_of_tendsto hlim
  exact Filter.Eventually.of_forall (fun k =>
    subset_closure (lagrangian_mem_bcValues ((hG k).sumJoin (hH k))))

theorem addAnchors_mem_bcClosure {r L D : ℕ} (hr : 0 < r)
    {x : ℝ} (hx : x ∈ bcClosure r L D) (k : ℕ) :
    (alpha (r + k) / alpha r) * x ∈ bcClosure (r + k) (L + k) D := by
  obtain ⟨n, G, hG, hlimG⟩ := exists_bc_sequence hx
  have hlim : Tendsto (fun j => (addAnchors (G j) k).lagrangian) atTop
      (𝓝 ((alpha (r + k) / alpha r) * x)) := by
    simp_rw [lagrangian_addAnchors _ hr k]
    exact tendsto_const_nhds.mul hlimG
  apply (isClosed_bcClosure _ _ _).mem_of_tendsto hlim
  exact Filter.Eventually.of_forall (fun j =>
    subset_closure (lagrangian_mem_bcValues ((hG j).addAnchors k)))

theorem normalized_join_mem_bcClosure {a b L₁ L₂ D₁ D₂ : ℕ}
    (ha : 0 < a) (hb : 0 < b) {x y : ℝ}
    (hx : x * alpha a ∈ bcClosure a L₁ D₁)
    (hy : y * alpha b ∈ bcClosure b L₂ D₂) :
    (x * y) * alpha (a + b) ∈ bcClosure (a + b) (L₁ + L₂) (max D₁ D₂) := by
  have h := join_mem_bcClosure ha hb hx hy
  have heq : (alpha (a + b) / (alpha a * alpha b)) * (x * alpha a) * (y * alpha b) =
      (x * y) * alpha (a + b) := by
    field_simp [(alpha_pos ha).ne', (alpha_pos hb).ne']
    <;> ring
  rwa [heq] at h

theorem normalized_addAnchors_mem_bcClosure {r L D : ℕ} (hr : 0 < r)
    {x : ℝ} (hx : x * alpha r ∈ bcClosure r L D) (k : ℕ) :
    x * alpha (r + k) ∈ bcClosure (r + k) (L + k) D := by
  have h := addAnchors_mem_bcClosure hr hx k
  have heq : (alpha (r + k) / alpha r) * (x * alpha r) = x * alpha (r + k) := by
    field_simp [(alpha_pos hr).ne']
    <;> ring
  rwa [heq] at h

/-- Products of the two normalized intervals fill the full normalized
product interval, with fixed bounds independent of the chosen point. -/
theorem join_normalized_intervals {a b L₁ L₂ D₁ D₂ : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hI : Icc (alpha a) (A * alpha a) ⊆ bcClosure a L₁ D₁)
    (hJ : Icc (alpha b) (B * alpha b) ⊆ bcClosure b L₂ D₂) :
    Icc (alpha (a + b)) ((A * B) * alpha (a + b)) ⊆
      bcClosure (a + b) (L₁ + L₂) (max D₁ D₂) := by
  intro z hz
  have hal := alpha_pos ha
  have hbl := alpha_pos hb
  have hcl := alpha_pos (show 0 < a + b by omega)
  let t := z / alpha (a + b)
  have ht1 : 1 ≤ t := (le_div_iff₀ hcl).mpr (by simpa using hz.1)
  have htAB : t ≤ A * B := (div_le_iff₀ hcl).mpr hz.2
  have htz : t * alpha (a + b) = z := div_mul_cancel₀ z hcl.ne'
  by_cases htA : t ≤ A
  · have hx : t * alpha a ∈ Icc (alpha a) (A * alpha a) :=
      ⟨by simpa using mul_le_mul_of_nonneg_right ht1 hal.le,
        mul_le_mul_of_nonneg_right htA hal.le⟩
    have hy : 1 * alpha b ∈ Icc (alpha b) (B * alpha b) :=
      ⟨by simp, mul_le_mul_of_nonneg_right hB hbl.le⟩
    have h := normalized_join_mem_bcClosure ha hb (hI hx) (hJ hy)
    simpa only [mul_one, htz] using h
  · have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
    have hratio1 : 1 ≤ t / A := (le_div_iff₀ hApos).mpr
      (by simpa using (le_of_not_ge htA : A ≤ t))
    have hratioB : t / A ≤ B := (div_le_iff₀ hApos).mpr (by nlinarith)
    have hx : A * alpha a ∈ Icc (alpha a) (A * alpha a) :=
      ⟨by simpa using mul_le_mul_of_nonneg_right hA hal.le, le_rfl⟩
    have hy : (t / A) * alpha b ∈ Icc (alpha b) (B * alpha b) :=
      ⟨by simpa using mul_le_mul_of_nonneg_right hratio1 hbl.le,
        mul_le_mul_of_nonneg_right hratioB hbl.le⟩
    have h := normalized_join_mem_bcClosure ha hb (hI hx) (hJ hy)
    have heq : A * (t / A) = t := by
      field_simp [hApos.ne']
      <;> ring
    simpa only [heq, htz] using h

theorem addAnchors_normalized_interval {r L D : ℕ} (hr : 0 < r) {A : ℝ}
    (hI : Icc (alpha r) (A * alpha r) ⊆ bcClosure r L D) (k : ℕ) :
    Icc (alpha (r + k)) (A * alpha (r + k)) ⊆ bcClosure (r + k) (L + k) D := by
  intro z hz
  have har := alpha_pos hr
  have hark := alpha_pos (show 0 < r + k by omega)
  let t := z / alpha (r + k)
  have ht1 : 1 ≤ t := (le_div_iff₀ hark).mpr (by simpa using hz.1)
  have htA : t ≤ A := (div_le_iff₀ hark).mpr hz.2
  have hx : t * alpha r ∈ Icc (alpha r) (A * alpha r) :=
    ⟨by simpa using mul_le_mul_of_nonneg_right ht1 har.le,
      mul_le_mul_of_nonneg_right htA har.le⟩
  have h := normalized_addAnchors_mem_bcClosure hr (hI hx) k
  have heq : t * alpha (r + k) = z := div_mul_cancel₀ z hark.ne'
  rwa [heq] at h

end SingleTuran
