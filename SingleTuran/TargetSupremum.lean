/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.TwoPartTargets
public import SingleTuran.ProductWeights
public import SingleTuran.SumJoins
public import SingleSpectrum.Turan.AsymptoticNormalization

/-! # The supremum approached by literal two-part targets

Independent optimal marginals are put on the left product.  The right
part has `n + 1` uniformly weighted vertices.  Its exact contribution is
the finite falling-factorial correction, which converges to one.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph Filter
open scoped BigOperators Topology

noncomputable def uniformCompleteValue (d n : ℕ) : ℝ :=
  (d.factorial : ℝ) * (n.choose d : ℝ) / (n : ℝ) ^ d

theorem polynomial_complete_uniformWeight (d n : ℕ) :
    (RGraph.complete : RGraph d (Fin n)).polynomial uniformWeight =
      uniformCompleteValue d n := by
  simp only [polynomial_uniformWeight, card_complete_edges, Fintype.card_fin,
    uniformCompleteValue]

theorem tendsto_uniformCompleteValue (d : ℕ) :
    Tendsto (fun n => uniformCompleteValue d (n + 1)) atTop (𝓝 1) :=
  (tendsto_factorial_choose_div_pow d).comp (tendsto_add_atTop_nat 1)

variable {r : ℕ} (J : Finset ℕ) (V : J → Type*)
  [∀ d, Fintype (V d)] [∀ d, DecidableEq (V d)]
  (T : ∀ d : J, RGraph d.val (V d))

theorem targetLayer_contains_sumJoin (n : ℕ) (d : J) (hd : d.val ≤ r) :
    (castUniformity (show d.val + (r - d.val) = r by omega)
      (sumJoin ((T d).samplePullback (fun a : ∀ c : J, V c => a d))
        (RGraph.complete : RGraph (r - d.val) (Fin n)))).edges ⊆
      (countLayer (twoPartTarget J V r T n) (targetLeft J V n) d.val).edges := by
  intro e he
  have he' : e ∈ (sumJoin ((T d).samplePullback (fun a : ∀ c : J, V c => a d))
      (RGraph.complete : RGraph (r - d.val) (Fin n))).edges := he
  obtain ⟨hleft, hright⟩ := mem_sumJoin.mp he'
  obtain ⟨hleftcard, hleftproj⟩ := mem_samplePullback.mp hleft
  have hrightcard := mem_complete.mp hright
  have hecard := Finset.card_toLeft_add_card_toRight (u := e)
  apply mem_countLayer.mpr
  constructor
  · apply (mem_twoPartTarget J V).mpr
    exact ⟨by omega, d, hleftcard, hleftproj⟩
  · rw [card_inter_targetLeft]
    exact hleftcard

theorem targetLayer_polynomial_ge_product (n : ℕ) (d : J) (hd : d.val ≤ r)
    {w : TargetVertex J V n → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (r.choose d.val : ℝ) *
        ((T d).samplePullback (fun a : ∀ c : J, V c => a d)).polynomial
          (fun a => w (Sum.inl a)) *
        (RGraph.complete : RGraph (r - d.val) (Fin n)).polynomial
          (fun v => w (Sum.inr v)) ≤
      (countLayer (twoPartTarget J V r T n) (targetLeft J V n) d.val).polynomial w := by
  have h := RGraph.polynomial_mono (targetLayer_contains_sumJoin J V T n d hd) hw
  rw [polynomial_castUniformity, polynomial_sumJoin,
    show d.val + (r - d.val) = r by omega] at h
  exact h

noncomputable def twoPartWeight (x : ∀ d : J, V d → ℝ) (p : ℝ) (n : ℕ) :
    TargetVertex J V (n + 1) → ℝ :=
  Sum.elim (fun a => p * independentWeight x a)
    (fun v : Fin (n + 1) => (1 - p) * uniformWeight v)

theorem twoPartWeight_mem_simplex (x : ∀ d : J, V d → ℝ)
    (hx : ∀ d, x d ∈ probabilitySimplex (V d)) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    twoPartWeight J V x p n ∈ probabilitySimplex (TargetVertex J V (n + 1)) := by
  have hprod := independentWeight_mem_simplex x hx
  have hunif := uniformWeight_mem_simplex (V := Fin (n + 1))
  constructor
  · intro v
    cases v with
    | inl a => exact mul_nonneg hp.1 (hprod.1 a)
    | inr b => exact mul_nonneg (sub_nonneg.mpr hp.2) (hunif.1 b)
  · simp only [twoPartWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hprod.2, hunif.2]
    ring

noncomputable def targetProfileLower (r : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ J, templateCoefficient J V T d * binomialWeight r d p *
    uniformCompleteValue (r - d) (n + 1)

theorem targetProfileLower_le_polynomial (x : ∀ d : J, V d → ℝ)
    (hx : ∀ d, x d ∈ probabilitySimplex (V d))
    (hopt : ∀ d, (T d).polynomial (x d) = (T d).lagrangian)
    (hJ : ∀ d ∈ J, d ≤ r) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    targetProfileLower J V T r p n ≤
      (twoPartTarget J V r T (n + 1)).polynomial (twoPartWeight J V x p n) := by
  rw [polynomial_eq_sum_countLayers _ _ J (twoPartTarget_counts J V r T (n + 1))]
  unfold targetProfileLower
  apply Finset.sum_le_sum
  intro d hd
  let δ : J := ⟨d, hd⟩
  have hbound := targetLayer_polynomial_ge_product J V T (n + 1) δ (hJ d hd)
    (twoPartWeight_mem_simplex J V x hx hp n).1
  have hleft :
      ((T δ).samplePullback (fun a : ∀ c : J, V c => a δ)).polynomial
        (fun a => twoPartWeight J V x p n (Sum.inl a)) = p ^ d * (T δ).lagrangian := by
    change ((T δ).samplePullback (fun a : ∀ c : J, V c => a δ)).polynomial
      (fun a => p * independentWeight x a) = _
    rw [polynomial_mul, polynomial_samplePullback,
      pushWeight_independentWeight x (fun c => (hx c).2), hopt δ]
  have hright : (RGraph.complete : RGraph (r - d) (Fin (n + 1))).polynomial
      (fun v => twoPartWeight J V x p n (Sum.inr v)) =
      (1 - p) ^ (r - d) * uniformCompleteValue (r - d) (n + 1) := by
    change (RGraph.complete : RGraph (r - d) (Fin (n + 1))).polynomial
      (fun v => (1 - p) * uniformWeight v) = _
    rw [polynomial_mul, polynomial_complete_uniformWeight]
  rw [hleft, hright] at hbound
  simpa only [δ, templateCoefficient, dif_pos hd, binomialWeight, mul_assoc, mul_comm,
    mul_left_comm] using hbound

theorem tendsto_targetProfileLower (p : ℝ) :
    Tendsto (fun n => targetProfileLower J V T r p n) atTop
      (𝓝 (profilePolynomial r J (templateCoefficient J V T) p)) := by
  unfold targetProfileLower profilePolynomial
  apply tendsto_finsetSum
  intro d hd
  simpa only [mul_one] using
    (tendsto_const_nhds.mul (tendsto_uniformCompleteValue (r - d)) :
      Tendsto (fun n => templateCoefficient J V T d * binomialWeight r d p *
        uniformCompleteValue (r - d) (n + 1)) atTop
        (𝓝 ((templateCoefficient J V T d * binomialWeight r d p) * 1)))

/-- Lemma 5.1: literal finite targets approach exactly the profile maximum. -/
theorem twoPartTarget_lagrangian_tendsto_profile [∀ d, Nonempty (V d)]
    (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r) :
    Tendsto (fun n => (twoPartTarget J V r T (n + 1)).lagrangian) atTop
      (𝓝 (profileMaximum r J (templateCoefficient J V T))) := by
  classical
  choose x hx hopt using fun d => (T d).exists_optimal
  obtain ⟨p, hp, hmax⟩ := profileMaximum_attained r J (templateCoefficient J V T)
  have hlow := tendsto_targetProfileLower (r := r) J V T p
  rw [hmax] at hlow
  apply hlow.squeeze tendsto_const_nhds
  · intro n
    exact (targetProfileLower_le_polynomial J V T x hx hopt
      (fun d hd => (hJ d hd).2) hp n).trans
      ((twoPartTarget J V r T (n + 1)).polynomial_le_lagrangian
        (twoPartWeight_mem_simplex J V x hx hp n))
  · intro n
    exact twoPartTarget_lagrangian_le_profile J V r T
      (fun d => Classical.choice (inferInstance : Nonempty (V d))) (n + 1) hJ

end SingleTuran
