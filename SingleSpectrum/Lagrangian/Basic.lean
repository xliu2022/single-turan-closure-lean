/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic
public import SingleSpectrum.Analysis.Simplex
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Normalized hypergraph Lagrangians

The normalization is exactly that of the paper: `r!` times the sum of edge monomials.
The maximum is taken over the ordinary finite probability simplex. On an empty
vertex type this uses the real supremum of the empty set, which is zero.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The normalized homogeneous edge polynomial. -/
def polynomial (H : RGraph r V) (x : V → ℝ) : ℝ :=
  (r.factorial : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v

theorem polynomial_nonneg (H : RGraph r V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ H.polynomial x := by
  apply mul_nonneg (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun e _ => Finset.prod_nonneg fun v _ => hx v

@[simp] theorem polynomial_empty (x : V → ℝ) :
    (empty : RGraph r V).polynomial x = 0 := by simp [polynomial, empty]

theorem polynomial_mono {H K : RGraph r V} (h : H.edges ⊆ K.edges)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : H.polynomial x ≤ K.polynomial x := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (by intro e _ _; exact Finset.prod_nonneg fun v _ => hx v)

theorem polynomial_mul (H : RGraph r V) (a : ℝ) (x : V → ℝ) :
    H.polynomial (fun v => a * x v) = a ^ r * H.polynomial x := by
  unfold polynomial
  have hterm : ∀ e ∈ H.edges, (∏ v ∈ e, a * x v) = a ^ r * ∏ v ∈ e, x v := by
    intro e he
    simp [Finset.prod_mul_distrib, H.uniform e he]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

theorem polynomial_map {W : Type*} [DecidableEq W] (H : RGraph r V) (f : V ↪ W)
    (x : W → ℝ) : (H.map f).polynomial x = H.polynomial (fun v => x (f v)) := by
  unfold polynomial map
  rw [Finset.sum_image (Finset.image_injective f.injective).injOn]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact Finset.prod_image f.injective.injOn

theorem polynomial_zero (H : RGraph r V) (hr : 0 < r) : H.polynomial (fun _ => 0) = 0 := by
  unfold polynomial
  have hterm : ∀ e ∈ H.edges, (∏ _v ∈ e, (0 : ℝ)) = 0 := by
    intro e he
    have hc : e.Nonempty := Finset.card_pos.mp (by rw [H.uniform e he]; exact hr)
    obtain ⟨v, hv⟩ := hc
    exact Finset.prod_eq_zero hv rfl
  simp only [Finset.sum_congr rfl hterm, Finset.sum_const_zero, mul_zero]

theorem polynomial_continuous [Fintype V] (H : RGraph r V) : Continuous H.polynomial := by
  unfold polynomial
  fun_prop

/-- The normalized Lagrangian, with the usual zero convention for an empty simplex. -/
noncomputable def lagrangian [Fintype V] (H : RGraph r V) : ℝ :=
  simplexMaximum H.polynomial

/-- Existence of an optimal probability vector. -/
theorem exists_optimal [Fintype V] [Nonempty V] (H : RGraph r V) :
    ∃ x ∈ probabilitySimplex V, H.polynomial x = H.lagrangian :=
  simplexMaximum_exists H.polynomial_continuous.continuousOn

theorem polynomial_le_lagrangian [Fintype V] (H : RGraph r V)
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V) : H.polynomial x ≤ H.lagrangian :=
  le_simplexMaximum H.polynomial_continuous.continuousOn hx

theorem lagrangian_le [Fintype V] [Nonempty V] (H : RGraph r V) {b : ℝ}
    (h : ∀ x ∈ probabilitySimplex V, H.polynomial x ≤ b) : H.lagrangian ≤ b :=
  simplexMaximum_le h

@[simp] theorem lagrangian_of_isEmpty [Fintype V] [IsEmpty V] (H : RGraph r V) :
    H.lagrangian = 0 := by
  have hs : probabilitySimplex V = ∅ := by
    ext x
    simp [probabilitySimplex]
  simp [lagrangian, simplexMaximum, hs]

theorem lagrangian_nonneg [Fintype V] (H : RGraph r V) : 0 ≤ H.lagrangian := by
  cases isEmpty_or_nonempty V
  · simp
  · obtain ⟨x, hx⟩ := probabilitySimplex_nonempty (V := V)
    exact (H.polynomial_nonneg hx.1).trans (H.polynomial_le_lagrangian hx)

@[simp] theorem lagrangian_empty [Fintype V] : (empty : RGraph r V).lagrangian = 0 := by
  cases isEmpty_or_nonempty V
  · simp
  · apply le_antisymm
    · apply lagrangian_le
      intro x _
      simp
    · exact lagrangian_nonneg _

/-- Adding edges cannot decrease the Lagrangian. -/
theorem lagrangian_mono [Fintype V] {H K : RGraph r V} (h : H.edges ⊆ K.edges) :
    H.lagrangian ≤ K.lagrangian := by
  cases isEmpty_or_nonempty V
  · simp
  · exact simplexMaximum_mono K.polynomial_continuous.continuousOn
      (fun _ hx => polynomial_mono h hx.1)

/-- An arbitrary nonnegative weighting is bounded by the Lagrangian times the
`r`th power of its total mass. The zero-mass case is handled separately. -/
theorem polynomial_le_mass_pow_lagrangian [Fintype V] (H : RGraph r V) (hr : 0 < r)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.polynomial x ≤ (∑ v, x v) ^ r * H.lagrangian := by
  let M := ∑ v, x v
  have hM : 0 ≤ M := Finset.sum_nonneg (fun v _ => hx v)
  rcases hM.eq_or_lt with hzero | hpos
  · have hz : ∀ v, x v = 0 := by
      intro v
      have hle := Finset.single_le_sum (fun w _ => hx w) (Finset.mem_univ v)
      have hMv : (∑ w, x w) = 0 := hzero.symm
      rw [hMv] at hle
      exact le_antisymm hle (hx v)
    simp only [show x = fun _ => 0 from funext hz, polynomial_zero H hr,
      Finset.sum_const_zero, zero_pow (Nat.ne_of_gt hr), zero_mul, le_refl]
  · let y : V → ℝ := fun v => x v / M
    have hy : y ∈ probabilitySimplex V := by
      refine ⟨fun v => div_nonneg (hx v) hpos.le, ?_⟩
      simp only [y, ← Finset.sum_div]
      exact div_self (ne_of_gt hpos)
    have hxy : x = fun v => M * y v := by
      funext v
      dsimp [y]
      field_simp
    rw [hxy, H.polynomial_mul]
    have hsum : (∑ v, M * y v) = M := by rw [← Finset.mul_sum, hy.2, mul_one]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (H.polynomial_le_lagrangian hy) (pow_nonneg hpos.le _)

/-- If an optimal vector for `H` is retained after edge deletion, its lost value is
an upper bound for the decrease in the maximum. -/
theorem lagrangian_sub_le_polynomial_sub [Fintype V] {H K : RGraph r V}
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V) (hopt : H.polynomial x = H.lagrangian) :
    H.lagrangian - K.lagrangian ≤ H.polynomial x - K.polynomial x := by
  have hK := K.polynomial_le_lagrangian hx
  linarith

/-- Deleting a specified edge, while retaining every ambient vertex. -/
def eraseEdge (H : RGraph r V) (e : Finset V) : RGraph r V where
  edges := H.edges.erase e
  uniform := by intro a ha; exact H.uniform a (Finset.mem_of_mem_erase ha)

@[simp] theorem eraseEdge_edges (H : RGraph r V) (e : Finset V) :
    (H.eraseEdge e).edges = H.edges.erase e := rfl

theorem polynomial_sub_eraseEdge (H : RGraph r V) {e : Finset V} (he : e ∈ H.edges)
    (x : V → ℝ) :
    H.polynomial x - (H.eraseEdge e).polynomial x = (r.factorial : ℝ) * ∏ v ∈ e, x v := by
  have hsum := Finset.sum_erase_add H.edges (fun a => ∏ v ∈ a, x v) he
  unfold polynomial eraseEdge
  dsimp only
  rw [← hsum]
  ring

/-- Exact finite version of the one-edge deletion estimate used in Claim 4.3. -/
theorem lagrangian_sub_eraseEdge_le [Fintype V] {H : RGraph r V}
    {e : Finset V} (he : e ∈ H.edges) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) (hopt : H.polynomial x = H.lagrangian) :
    H.lagrangian - (H.eraseEdge e).lagrangian ≤ (r.factorial : ℝ) * ∏ v ∈ e, x v := by
  calc
    H.lagrangian - (H.eraseEdge e).lagrangian ≤
      H.polynomial x - (H.eraseEdge e).polynomial x :=
        lagrangian_sub_le_polynomial_sub hx hopt
    _ = _ := H.polynomial_sub_eraseEdge he x

section Pushforward

variable [Fintype V] {W : Type*} [Fintype W] [DecidableEq W]

/-- Push a vector of vertex masses forward along an arbitrary vertex map. -/
def pushWeight (f : V → W) (x : V → ℝ) (w : W) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v => f v = w), x v

omit [DecidableEq V] [Fintype W] in
theorem pushWeight_nonneg (f : V → W) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (w : W) :
    0 ≤ pushWeight f x w := Finset.sum_nonneg (fun v _ => hx v)

omit [DecidableEq V] in
theorem sum_pushWeight (f : V → W) (x : V → ℝ) :
    ∑ w, pushWeight f x w = ∑ v, x v := Finset.sum_fiberwise Finset.univ f x

omit [DecidableEq V] in
theorem pushWeight_mem_simplex (f : V → W) {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    pushWeight f x ∈ probabilitySimplex W :=
  ⟨pushWeight_nonneg f hx.1, (sum_pushWeight f x).trans hx.2⟩

end Pushforward

section UniformityBounds

variable [Fintype V]

omit [Fintype V] in
/-- A vertex-weighted link counts exactly the edges containing that vertex. -/
theorem mul_polynomial_linkAt (H : RGraph (r + 1) V) (x : V → ℝ) (v : V) :
    x v * (H.linkAt v).polynomial x = (r.factorial : ℝ) *
      ∑ e ∈ H.edges, if v ∈ e then ∏ z ∈ e, x z else 0 := by
  have hinj : ∀ e ∈ H.edges.filter (fun e => v ∈ e),
      ∀ e' ∈ H.edges.filter (fun e => v ∈ e), e.erase v = e'.erase v → e = e' := by
    intro e he e' he' h
    exact erase_injOn_containing v (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').2 h
  change x v * ((r.factorial : ℝ) *
    ∑ a ∈ (H.edges.filter (fun e => v ∈ e)).image (fun e => e.erase v), ∏ z ∈ a, x z) = _
  rw [Finset.sum_image hinj]
  calc
    x v * ((r.factorial : ℝ) * ∑ e ∈ H.edges.filter (fun e => v ∈ e), ∏ z ∈ e.erase v, x z) =
        (r.factorial : ℝ) * ∑ e ∈ H.edges.filter (fun e => v ∈ e), x v * ∏ z ∈ e.erase v, x z := by
          rw [← Finset.mul_sum]
          ring
    _ = (r.factorial : ℝ) * ∑ e ∈ H.edges.filter (fun e => v ∈ e), ∏ z ∈ e, x z := by
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      exact Finset.mul_prod_erase e x (Finset.mem_filter.mp he).2
    _ = _ := by rw [Finset.sum_filter]

/-- The normalized homogeneous identity: the sum of vertex-weighted link
polynomials equals the original polynomial. -/
theorem polynomial_eq_sum_links (H : RGraph (r + 1) V) (x : V → ℝ) :
    H.polynomial x = ∑ v, x v * (H.linkAt v).polynomial x := by
  symm
  calc
    (∑ v, x v * (H.linkAt v).polynomial x) =
        ∑ v, (r.factorial : ℝ) * ∑ e ∈ H.edges, if v ∈ e then ∏ z ∈ e, x z else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      exact H.mul_polynomial_linkAt x v
    _ = (r.factorial : ℝ) * ∑ e ∈ H.edges, ∑ v, if v ∈ e then ∏ z ∈ e, x z else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (r.factorial : ℝ) * ∑ e ∈ H.edges, ((r + 1 : ℕ) : ℝ) * ∏ z ∈ e, x z := by
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      simp [H.uniform e he]
    _ = H.polynomial x := by
      rw [← Finset.mul_sum]
      simp only [polynomial, Nat.factorial_succ, Nat.cast_mul]
      ring

/-- The edge polynomial is bounded by the corresponding power of the total
vertex mass. This includes all nonnegative vectors, not just probabilities. -/
theorem polynomial_le_sum_pow (H : RGraph r V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.polynomial x ≤ (∑ v, x v) ^ r := by
  induction r with
  | zero =>
    have hsub : H.edges ⊆ {∅} := by
      intro e he
      have hz := H.uniform e he
      simp [Finset.card_eq_zero.mp hz]
    calc
      H.polynomial x ≤ (Nat.factorial 0 : ℝ) * ∑ e ∈ ({∅} : Finset (Finset V)), ∏ v ∈ e, x v := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (by intro e _ _; exact Finset.prod_nonneg fun v _ => hx v)
      _ = (∑ v, x v) ^ 0 := by simp
  | succ r ih =>
    rw [H.polynomial_eq_sum_links]
    calc
      (∑ v, x v * (H.linkAt v).polynomial x) ≤ ∑ v, x v * (∑ w, x w) ^ r := by
        apply Finset.sum_le_sum
        intro v _
        exact mul_le_mul_of_nonneg_left (ih (H.linkAt v)) (hx v)
      _ = (∑ v, x v) ^ (r + 1) := by rw [← Finset.sum_mul, pow_succ]; ring

theorem polynomial_le_one (H : RGraph r V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) : H.polynomial x ≤ 1 := by
  simpa [hx.2] using H.polynomial_le_sum_pow hx.1

/-- Every normalized Lagrangian lies in `[0, 1]`. -/
theorem lagrangian_le_one (H : RGraph r V) : H.lagrangian ≤ 1 := by
  cases isEmpty_or_nonempty V
  · simp
  · exact H.lagrangian_le fun _ hx => H.polynomial_le_one hx

theorem lagrangian_mem_Icc (H : RGraph r V) : H.lagrangian ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨H.lagrangian_nonneg, H.lagrangian_le_one⟩

theorem polynomial_linkAt_le (H : RGraph (r + 1) V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (v : V) :
    (H.linkAt v).polynomial x ≤ ((∑ w, x w) - x v) ^ r := by
  let y := Function.update x v 0
  have hy : ∀ w, 0 ≤ y w := by
    intro w
    by_cases h : w = v
    · simp [y, h]
    · simp [y, h, hx w]
  have hpoly : (H.linkAt v).polynomial x = (H.linkAt v).polynomial y := by
    unfold polynomial
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.prod_congr rfl
    intro w hw
    have hne : w ≠ v := by intro h; subst w; exact H.linkAt_not_mem v he hw
    simp [y, hne]
  have hsum : ∑ w, y w = (∑ w, x w) - x v := by
    have h := Finset.sum_erase_add Finset.univ x (Finset.mem_univ v)
    simp only [y, Finset.sum_update_of_mem (Finset.mem_univ v),
      Finset.sdiff_singleton_eq_erase, zero_add]
    linarith
  rw [hpoly]
  simpa [hsum] using (H.linkAt v).polynomial_le_sum_pow hy

/-- Every finite hypergraph of uniformity at least two has Lagrangian strictly
less than one. -/
theorem lagrangian_lt_one_add_two (H : RGraph (r + 2) V) : H.lagrangian < 1 := by
  cases isEmpty_or_nonempty V
  · simp
  · obtain ⟨x, hx, hopt⟩ := H.exists_optimal
    have hpos : ∃ v, 0 < x v := by
      by_contra h
      push Not at h
      have hz : ∀ v, x v = 0 := fun v => le_antisymm (h v) (hx.1 v)
      have hh := hx.2
      simp [hz] at hh
    obtain ⟨v, hv⟩ := hpos
    have hlink : ∀ w, (H.linkAt w).polynomial x ≤ 1 - x w := by
      intro w
      have h0 : 0 ≤ 1 - x w := sub_nonneg.mpr (simplex_le_one hx w)
      have h1 : 1 - x w ≤ 1 := by linarith [hx.1 w]
      calc
        (H.linkAt w).polynomial x ≤ (1 - x w) ^ (r + 1) := by
          simpa [hx.2] using H.polynomial_linkAt_le hx.1 w
        _ ≤ 1 - x w := by
          rw [pow_succ]
          exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)
    have hsum : (∑ w, x w * (H.linkAt w).polynomial x) < ∑ w, x w := by
      apply Finset.sum_lt_sum
      · intro w _
        calc
          x w * (H.linkAt w).polynomial x ≤ x w * (1 - x w) :=
            mul_le_mul_of_nonneg_left (hlink w) (hx.1 w)
          _ ≤ x w := by nlinarith [sq_nonneg (x w)]
      · refine ⟨v, Finset.mem_univ _, ?_⟩
        have hle := mul_le_mul_of_nonneg_left (hlink v) hv.le
        nlinarith [sq_pos_of_pos hv]
    rw [← H.polynomial_eq_sum_links, hx.2, hopt] at hsum
    exact hsum

theorem lagrangian_lt_one (H : RGraph r V) (hr : 2 ≤ r) : H.lagrangian < 1 := by
  cases r with
  | zero => omega
  | succ r =>
    cases r with
    | zero => omega
    | succ k => exact lagrangian_lt_one_add_two H

/-- Constant probability weights on a nonempty finite vertex type. -/
noncomputable def uniformWeight : V → ℝ := fun _ => (Fintype.card V : ℝ)⁻¹

omit [DecidableEq V] in
theorem uniformWeight_mem_simplex [Nonempty V] :
    uniformWeight (V := V) ∈ probabilitySimplex V := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp [uniformWeight, hn]

/-- The uniform weighting realizes the normalized edge count `r! |H| / n^r`. -/
theorem polynomial_uniformWeight (H : RGraph r V) :
    H.polynomial uniformWeight = (r.factorial : ℝ) * H.edges.card / (Fintype.card V : ℝ) ^ r := by
  unfold polynomial
  have hterm : ∀ e ∈ H.edges, (∏ v ∈ e, uniformWeight (V := V) v) =
      ((Fintype.card V : ℝ)⁻¹) ^ r := by
    intro e he
    simp [uniformWeight, H.uniform e he]
  rw [Finset.sum_congr rfl hterm]
  simp [div_eq_mul_inv, mul_assoc]

theorem normalized_edge_count_le_lagrangian [Nonempty V] (H : RGraph r V) :
    (r.factorial : ℝ) * H.edges.card / (Fintype.card V : ℝ) ^ r ≤ H.lagrangian := by
  rw [← H.polynomial_uniformWeight]
  exact H.polynomial_le_lagrangian uniformWeight_mem_simplex

theorem edges_nonempty_of_lagrangian_pos (H : RGraph r V) (h : 0 < H.lagrangian) :
    H.edges.Nonempty := by
  by_contra hn
  have he : H = empty := RGraph.ext (Finset.not_nonempty_iff_eq_empty.mp hn)
  simp [he] at h

end UniformityBounds

end SingleSpectrum.RGraph
