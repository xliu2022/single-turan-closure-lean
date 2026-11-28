/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCFOverlap
public import SingleTuran.EndpointCompactMaximum

/-! # The rational transform of the continued fraction

This is the explicit scalar function in the weighted optimizer formula.
Its monotonicity and Lipschitz estimate are derived from an exact difference
identity, and then applied to the proved continued-fraction limit.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set Filter
open scoped Topology

noncomputable def psiTransform (μ₁ μ₂ γ ν β x : ℝ) : ℝ :=
  μ₁ + μ₂ + γ + β ^ 2 * x / (ν + 2 * β * x)

theorem psiTransform_sub {μ₁ μ₂ γ ν β x y : ℝ}
    (hx : ν + 2 * β * x ≠ 0) (hy : ν + 2 * β * y ≠ 0) :
    psiTransform μ₁ μ₂ γ ν β x - psiTransform μ₁ μ₂ γ ν β y =
      β ^ 2 * ν * (x - y) / ((ν + 2 * β * x) * (ν + 2 * β * y)) := by
  simp only [psiTransform, add_sub_add_left_eq_sub]
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

theorem psiTransform_monotone {μ₁ μ₂ γ ν β : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β) :
    MonotoneOn (psiTransform μ₁ μ₂ γ ν β) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hdx : 0 < ν + 2 * β * x := by positivity
  have hdy : 0 < ν + 2 * β * y := by positivity
  apply sub_nonneg.mp
  rw [psiTransform_sub hdy.ne' hdx.ne']
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hν.le) (sub_nonneg.mpr hxy))
    (mul_nonneg hdy.le hdx.le)

theorem psiTransform_strictMono {μ₁ μ₂ γ ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) :
    StrictMonoOn (psiTransform μ₁ μ₂ γ ν β) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hdx : 0 < ν + 2 * β * x := by positivity
  have hdy : 0 < ν + 2 * β * y := by positivity
  apply sub_pos.mp
  rw [psiTransform_sub hdy.ne' hdx.ne']
  exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hβ) hν) (sub_pos.mpr hxy))
    (mul_pos hdy hdx)

theorem psiTransform_lipschitz {μ₁ μ₂ γ ν β x y : ℝ}
    (hν : 0 < ν) (hβ : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |psiTransform μ₁ μ₂ γ ν β x - psiTransform μ₁ μ₂ γ ν β y| ≤
      β ^ 2 / ν * |x - y| := by
  have hdx : 0 < ν + 2 * β * x := by positivity
  have hdy : 0 < ν + 2 * β * y := by positivity
  have hden : ν ^ 2 ≤ (ν + 2 * β * x) * (ν + 2 * β * y) := by
    have hprod := mul_le_mul
      (show ν ≤ ν + 2 * β * x from le_add_of_nonneg_right (by positivity))
      (show ν ≤ ν + 2 * β * y from le_add_of_nonneg_right (by positivity)) hν.le hdx.le
    nlinarith
  rw [psiTransform_sub hdx.ne' hdy.ne', abs_div, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg β), abs_of_pos hν,
    abs_of_pos (mul_pos hdx hdy)]
  calc
    β ^ 2 * ν * |x - y| / ((ν + 2 * β * x) * (ν + 2 * β * y)) ≤
        β ^ 2 * ν * |x - y| / ν ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hν) hden
    _ = β ^ 2 / ν * |x - y| := by field_simp

theorem continuous_psiTransform {A : Type*} [TopologicalSpace A]
    {μ₁ μ₂ γ ν β x : A → ℝ}
    (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂) (hγ : Continuous γ)
    (hν : Continuous ν) (hβ : Continuous β) (hx : Continuous x)
    (hden : ∀ p, ν p + 2 * β p * x p ≠ 0) :
    Continuous (fun p => psiTransform (μ₁ p) (μ₂ p) (γ p) (ν p) (β p) (x p)) := by
  unfold psiTransform
  exact ((hμ₁.add hμ₂).add hγ).add
    (((hβ.pow 2).mul hx).div (hν.add ((continuous_const.mul hβ).mul hx)) hden)

noncomputable def psi (μ₁ μ₂ γ ν β : ℝ) (ω : ℕ → Digit) : ℝ :=
  psiTransform μ₁ μ₂ γ ν β (xi ω (γ / ν))

noncomputable def finitePsi (μ₁ μ₂ γ ν β : ℝ) (ω : ℕ → Digit) (n : ℕ) : ℝ :=
  psiTransform μ₁ μ₂ γ ν β (cfTruncation ω (γ / ν) n)

theorem finitePsi_error {μ₁ μ₂ γ ν β : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β)
    (hs : γ / ν ∈ parameterInterval) (ω : ℕ → Digit) (n : ℕ) :
    0 ≤ psi μ₁ μ₂ γ ν β ω - finitePsi μ₁ μ₂ γ ν β ω n ∧
      psi μ₁ μ₂ γ ν β ω - finitePsi μ₁ μ₂ γ ν β ω n ≤
        (β ^ 2 / ν) * ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n) := by
  have hξ := xi_mem_tailInterval ω hs
  have ht := cfTruncation_mem_tailInterval ω hs n
  have he := cfTruncation_error ω hs n
  have hmono := psiTransform_monotone (μ₁ := μ₁) (μ₂ := μ₂) (γ := γ) hν hβ ht.1 hξ.1
    (sub_nonneg.mp he.1)
  have hnonneg : 0 ≤ psi μ₁ μ₂ γ ν β ω - finitePsi μ₁ μ₂ γ ν β ω n := sub_nonneg.mpr hmono
  refine ⟨hnonneg, ?_⟩
  have hbound := psiTransform_lipschitz (μ₁ := μ₁) (μ₂ := μ₂) (γ := γ) hν hβ hξ.1 ht.1
  rw [abs_of_nonneg he.1] at hbound
  have hmul := mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ β ^ 2 / ν)
  exact (le_abs_self _).trans (hbound.trans hmul)

theorem psi_monotone_digits {μ₁ μ₂ γ ν β : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β)
    (hs : γ / ν ∈ parameterInterval) : Monotone (psi μ₁ μ₂ γ ν β) := by
  intro ω η hωη
  exact psiTransform_monotone hν hβ (xi_mem_tailInterval ω hs).1
    (xi_mem_tailInterval η hs).1 (xi_monotone_digits hωη hs)

theorem monotone_finitePsi {μ₁ μ₂ γ ν β : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β)
    (hs : γ / ν ∈ parameterInterval) (ω : ℕ → Digit) :
    Monotone (finitePsi μ₁ μ₂ γ ν β ω) := by
  intro m n hmn
  exact psiTransform_monotone hν hβ (cfTruncation_mem_tailInterval ω hs m).1
    (cfTruncation_mem_tailInterval ω hs n).1 (monotone_cfTruncation ω hs hmn)

theorem psi_adjacent_prefix_overlap {μ₁ μ₂ γ ν β : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β)
    (hs : γ / ν ∈ parameterInterval) (ω : ℕ → Digit) (n : ℕ)
    {d e : Digit} (hde : e.val = d.val + 1) :
    psi μ₁ μ₂ γ ν β (cfSplice ω n (cfCons e (fun _ => (0 : Digit)))) ≤
      psi μ₁ μ₂ γ ν β (cfSplice ω n (cfCons d (fun _ => (9 : Digit)))) := by
  exact psiTransform_monotone hν hβ (xi_mem_tailInterval _ hs).1
    (xi_mem_tailInterval _ hs).1 (xi_adjacent_prefix_overlap ω n hs hde)

theorem psi_cylinder_width {μ₁ μ₂ γ ν β : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β)
    (hs : γ / ν ∈ parameterInterval) (ω : ℕ → Digit) (n : ℕ) :
    psi μ₁ μ₂ γ ν β (cfSplice ω n (fun _ => (9 : Digit))) -
      psi μ₁ μ₂ γ ν β (cfSplice ω n (fun _ => (0 : Digit))) ≤
        (β ^ 2 / ν) * ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n) := by
  have hmin := xi_mem_tailInterval (fun _ => (0 : Digit)) hs
  have hmax := xi_mem_tailInterval (fun _ => (9 : Digit)) hs
  have hξ : |xi (cfSplice ω n (fun _ => (9 : Digit))) (γ / ν) -
      xi (cfSplice ω n (fun _ => (0 : Digit))) (γ / ν)| ≤
        (3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n := by
    rw [xi_splice ω n _ hs, xi_splice ω n _ hs]
    have he := cfPrefix_lipschitz ω hs hmax hmin n
    have hgap : |xi (fun _ => (9 : Digit)) (γ / ν) -
        xi (fun _ => (0 : Digit)) (γ / ν)| ≤ (3 / 4 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hmin.1, hmin.2, hmax.1, hmax.2]
    exact (he.trans (mul_le_mul_of_nonneg_left hgap (by positivity))).trans_eq (by ring)
  have hbound := psiTransform_lipschitz (μ₁ := μ₁) (μ₂ := μ₂) (γ := γ) hν hβ
    (xi_mem_tailInterval (cfSplice ω n (fun _ => (9 : Digit))) hs).1
    (xi_mem_tailInterval (cfSplice ω n (fun _ => (0 : Digit))) hs).1
  exact (le_abs_self _).trans
    (hbound.trans (mul_le_mul_of_nonneg_left hξ (by positivity)))

theorem psi_constant_strict_gap {μ₁ μ₂ γ ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hs : γ / ν ∈ parameterInterval) :
    psi μ₁ μ₂ γ ν β (fun _ => (0 : Digit)) <
      psi μ₁ μ₂ γ ν β (fun _ => (9 : Digit)) := by
  apply psiTransform_strictMono hν hβ (xi_mem_tailInterval _ hs).1
    (xi_mem_tailInterval _ hs).1
  linarith [xi_constant_gap hs]

theorem continuous_psi {A : Type*} [TopologicalSpace A]
    {μ₁ μ₂ γ ν β : A → ℝ} {ω : A → ℕ → Digit}
    (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂) (hγ : Continuous γ)
    (hν : Continuous ν) (hβ : Continuous β) (hω : Continuous ω)
    (hνpos : ∀ p, 0 < ν p) (hβnonneg : ∀ p, 0 ≤ β p)
    (hs : ∀ p, γ p / ν p ∈ parameterInterval) :
    Continuous (fun p => psi (μ₁ p) (μ₂ p) (γ p) (ν p) (β p) (ω p)) := by
  have hparam : Continuous (fun p => (⟨γ p / ν p, hs p⟩ : CFParameter)) :=
    (hγ.div hν (fun p => (hνpos p).ne')).subtype_mk _
  have hξ : Continuous (fun p => xi (ω p) (γ p / ν p)) :=
    continuous_xi.comp (hω.prodMk hparam)
  exact continuous_psiTransform hμ₁ hμ₂ hγ hν hβ hξ (fun p => by
    have hξnonneg := (xi_mem_tailInterval (ω p) (hs p)).1
    exact ne_of_gt (add_pos_of_pos_of_nonneg (hνpos p)
      (mul_nonneg (mul_nonneg (by norm_num) (hβnonneg p)) hξnonneg)))

theorem continuous_finitePsi {A : Type*} [TopologicalSpace A]
    {μ₁ μ₂ γ ν β : A → ℝ} {ω : A → ℕ → Digit}
    (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂) (hγ : Continuous γ)
    (hν : Continuous ν) (hβ : Continuous β) (hω : Continuous ω)
    (hνpos : ∀ p, 0 < ν p) (hβnonneg : ∀ p, 0 ≤ β p)
    (hs : ∀ p, γ p / ν p ∈ parameterInterval) (n : ℕ) :
    Continuous (fun p => finitePsi (μ₁ p) (μ₂ p) (γ p) (ν p) (β p) (ω p) n) := by
  have hparam : Continuous (fun p => (⟨γ p / ν p, hs p⟩ : CFParameter)) :=
    (hγ.div hν (fun p => (hνpos p).ne')).subtype_mk _
  have ht : Continuous (fun p => cfTruncation (ω p) (γ p / ν p) n) :=
    (continuous_cfTruncation n).comp (hω.prodMk hparam)
  exact continuous_psiTransform hμ₁ hμ₂ hγ hν hβ ht (fun p => by
    have htnonneg := (cfTruncation_mem_tailInterval (ω p) (hs p) n).1
    exact ne_of_gt (add_pos_of_pos_of_nonneg (hνpos p)
      (mul_nonneg (mul_nonneg (by norm_num) (hβnonneg p)) htnonneg)))

end SingleTuran.Endpoint
