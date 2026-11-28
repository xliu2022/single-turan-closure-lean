/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Support
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Prod

/-! # Independent finite sampling and edge polynomials

All expectations in this module are finite weighted sums. No measure-space
assumption or probabilistic oracle is used.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The weight of an independent sample, one draw for each position. -/
def sampleWeight (x : V → ℝ) (f : I → V) : ℝ := ∏ i, x (f i)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem sampleWeight_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (f : I → V) :
    0 ≤ sampleWeight x f := Finset.prod_nonneg fun i _ => hx (f i)

omit [DecidableEq V] in
theorem sum_sampleWeight (x : V → ℝ) :
    (∑ f : I → V, sampleWeight x f) = (∑ v, x v) ^ Fintype.card I := by
  unfold sampleWeight
  rw [← Fintype.prod_sum]
  simp

omit [DecidableEq V] in
theorem sum_sampleWeight_eq_one {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    (∑ f : I → V, sampleWeight x f) = 1 := by rw [sum_sampleWeight, hx.2, one_pow]

/-- The set of vertices observed at the sample positions. -/
def tupleRange (f : I → V) : Finset V := Finset.univ.image f

omit [Fintype V] [DecidableEq I] in
@[simp] theorem mem_tupleRange {f : I → V} {v : V} : v ∈ tupleRange f ↔ ∃ i, f i = v := by
  simp [tupleRange]

omit [Fintype V] in
theorem tupleRange_cons (v : V) (f : Fin r → V) :
    tupleRange (Fin.cons v f) = insert v (tupleRange f) := by
  ext w
  simp [mem_tupleRange, Fin.exists_fin_succ, eq_comm]

omit [Fintype V] in
theorem tupleRange_cons_mem_iff (H : RGraph (r + 1) V) (v : V) (f : Fin r → V) :
    tupleRange (Fin.cons v f) ∈ H.edges ↔ tupleRange f ∈ (H.linkAt v).edges := by
  rw [tupleRange_cons]
  constructor
  · intro h
    have hv : v ∉ tupleRange f := by
      intro hv
      have hc := H.uniform _ h
      rw [Finset.insert_eq_of_mem hv] at hc
      have hle : (tupleRange f).card ≤ r := by
        exact (Finset.card_image_le).trans_eq (by simp)
      omega
    apply Finset.mem_image.mpr
    refine ⟨insert v (tupleRange f), Finset.mem_filter.mpr ⟨h, Finset.mem_insert_self _ _⟩, ?_⟩
    simp [hv]
  · intro h
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
    have hv := (Finset.mem_filter.mp he).2
    rw [← heq, Finset.insert_erase hv]
    exact (Finset.mem_filter.mp he).1

/-- The finite weighted probability that exactly `r` independent positions form
an edge, without imposing any arbitrary order on the edge set. -/
def edgeSampleMass (H : RGraph r V) (x : V → ℝ) : ℝ :=
  ∑ f : Fin r → V, if tupleRange f ∈ H.edges then sampleWeight x f else 0

theorem edgeSampleMass_succ (H : RGraph (r + 1) V) (x : V → ℝ) :
    H.edgeSampleMass x = ∑ v, x v * (H.linkAt v).edgeSampleMass x := by
  unfold edgeSampleMass
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => V)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  change (if tupleRange (Fin.cons v f) ∈ H.edges then sampleWeight x (Fin.cons v f) else 0) =
    x v * (if tupleRange f ∈ (H.linkAt v).edges then sampleWeight x f else 0)
  simp only [tupleRange_cons_mem_iff]
  by_cases h : tupleRange f ∈ (H.linkAt v).edges
  · simp [h, sampleWeight, Fin.prod_univ_succ]
  · simp [h]

/-- The normalization `r!` is exactly the probability of an unordered edge in
`r` independent draws. The proof is by links rather than permutation counting. -/
theorem edgeSampleMass_eq_polynomial (H : RGraph r V) (x : V → ℝ) :
    H.edgeSampleMass x = H.polynomial x := by
  induction r with
  | zero =>
    by_cases h : ∅ ∈ H.edges
    · have heq : H.edges = {∅} := by
        ext e
        constructor
        · intro he
          simp [Finset.card_eq_zero.mp (H.uniform e he)]
        · intro he
          simpa [Finset.mem_singleton.mp he] using h
      simp [edgeSampleMass, sampleWeight, tupleRange, polynomial, heq]
    · have heq : H.edges = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact h ((Finset.card_eq_zero.mp (H.uniform e he)) ▸ he)
      simp [edgeSampleMass, tupleRange, polynomial, heq]
  | succ r ih =>
    rw [edgeSampleMass_succ, H.polynomial_eq_sum_links]
    apply Finset.sum_congr rfl
    intro v _
    rw [ih]

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem tupleRange_restrict (f : I → V) (s : Finset I) :
    tupleRange (fun i : s => f i) = s.image f := by
  ext v
  simp [tupleRange]

/-- The edge probability is independent of the choice of a finite type of `r`
positions. -/
theorem edgeSampleMass_eq_polynomial_of_card (H : RGraph r V) (x : V → ℝ)
    (hI : Fintype.card I = r) :
    (∑ f : I → V, if tupleRange f ∈ H.edges then sampleWeight x f else 0) = H.polynomial x := by
  classical
  let e : I ≃ Fin r := Fintype.equivFinOfCardEq hI
  let E : (Fin r → V) ≃ (I → V) := Equiv.arrowCongr e.symm (Equiv.refl V)
  have hE (f : Fin r → V) : E f = fun i => f (e i) := rfl
  have hrange (f : Fin r → V) : tupleRange (E f) = tupleRange f := by
    ext v
    simp only [mem_tupleRange, hE]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, hi⟩
  have hweight (f : Fin r → V) : sampleWeight x (E f) = sampleWeight x f :=
    e.prod_comp (fun i => x (f i))
  calc
    (∑ f : I → V, if tupleRange f ∈ H.edges then sampleWeight x f else 0) =
        ∑ f : Fin r → V, if tupleRange (E f) ∈ H.edges then sampleWeight x (E f) else 0 :=
      (E.sum_comp _).symm
    _ = H.edgeSampleMass x := by simp only [hrange, hweight, edgeSampleMass]
    _ = H.polynomial x := H.edgeSampleMass_eq_polynomial x

omit [DecidableEq V] in
/-- Summing out the positions outside `s` leaves the independent distribution on
`s`. This finite marginal identity will be used for each potential sampled edge. -/
theorem sum_sampleWeight_restrict {x : V → ℝ} (hx : x ∈ probabilitySimplex V)
    (s : Finset I) (F : (s → V) → ℝ) :
    (∑ f : I → V, sampleWeight x f * F (fun i : s => f i)) =
      ∑ g : s → V, sampleWeight x g * F g := by
  classical
  let E : (I → V) ≃ ((s → V) × ({i // i ∉ s} → V)) :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => V)
  have hrestr (g : s → V) (h : {i // i ∉ s} → V) :
      (fun i : s => E.symm (g, h) i) = g := by
    funext i
    simp [E, Equiv.piEquivPiSubtypeProd, i.property]
  have hweight (g : s → V) (h : {i // i ∉ s} → V) :
      sampleWeight x (E.symm (g, h)) = sampleWeight x g * sampleWeight x h := by
    unfold sampleWeight
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : I => i ∈ s)]
    congr 1
    · have hinst : (Subtype.fintype (fun i : I => i ∈ s)) = Finset.Subtype.fintype s :=
        Subsingleton.elim _ _
      rw [hinst]
      apply Finset.prod_congr rfl
      intro i _
      simp [E, Equiv.piEquivPiSubtypeProd, i.property]
    · apply Fintype.prod_equiv (Equiv.refl _)
      intro i
      simp [E, Equiv.piEquivPiSubtypeProd, i.property]
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  simp only [hrestr, hweight]
  calc
    (∑ h : {i // i ∉ s} → V, sampleWeight x g * sampleWeight x h * F g) =
        sampleWeight x g * F g * ∑ h : {i // i ∉ s} → V, sampleWeight x h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ = _ := by rw [sum_sampleWeight_eq_one hx, mul_one]

/-- Every `r`-set of sample positions is an edge with probability `p_H(x)`. -/
theorem sum_sampleWeight_edge_indicator (H : RGraph r V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) {s : Finset I} (hs : s.card = r) :
    (∑ f : I → V, sampleWeight x f * (if s.image f ∈ H.edges then 1 else 0)) =
      H.polynomial x := by
  calc
    (∑ f : I → V, sampleWeight x f * (if s.image f ∈ H.edges then 1 else 0)) =
        ∑ g : s → V, sampleWeight x g * (if tupleRange g ∈ H.edges then 1 else 0) := by
      simpa only [tupleRange_restrict] using
        sum_sampleWeight_restrict hx s (fun g => if tupleRange g ∈ H.edges then 1 else 0)
    _ = ∑ g : s → V, if tupleRange g ∈ H.edges then sampleWeight x g else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      split_ifs <;> simp
    _ = H.polynomial x := H.edgeSampleMass_eq_polynomial_of_card x (by simpa using hs)

/-- The exact edge-count expectation in the sampled hypergraph. -/
theorem expected_sample_edges (H : RGraph r V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    (∑ f : I → V, sampleWeight x f * ((H.samplePullback f).edges.card : ℝ)) =
      ((Fintype.card I).choose r : ℝ) * H.polynomial x := by
  calc
    (∑ f : I → V, sampleWeight x f * ((H.samplePullback f).edges.card : ℝ)) =
        ∑ f : I → V, sampleWeight x f *
          ∑ s ∈ (Finset.univ : Finset I).powersetCard r, if s.image f ∈ H.edges then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [samplePullback, Finset.natCast_card_filter]
    _ = ∑ s ∈ (Finset.univ : Finset I).powersetCard r,
          ∑ f : I → V, sampleWeight x f * (if s.image f ∈ H.edges then 1 else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ _s ∈ (Finset.univ : Finset I).powersetCard r, H.polynomial x := by
      apply Finset.sum_congr rfl
      intro s hs
      exact H.sum_sampleWeight_edge_indicator hx (Finset.mem_powersetCard.mp hs).2
    _ = _ := by simp

/-- Uniform bounds on every sampled hypergraph give a bound on the edge
polynomial, by taking the finite expectation. -/
theorem polynomial_le_of_sample_edge_bound (H : RGraph r V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) {b : ℝ} (hr : r ≤ Fintype.card I)
    (hb : ∀ f : I → V, ((H.samplePullback f).edges.card : ℝ) ≤ b) :
    H.polynomial x ≤ b / ((Fintype.card I).choose r : ℝ) := by
  have hc : (0 : ℝ) < (Fintype.card I).choose r := by exact_mod_cast Nat.choose_pos hr
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm, ← H.expected_sample_edges (I := I) hx]
  calc
    (∑ f : I → V, sampleWeight x f * ((H.samplePullback f).edges.card : ℝ)) ≤
        ∑ f : I → V, sampleWeight x f * b := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_left (hb f) (sampleWeight_nonneg hx.1 f)
    _ = b := by rw [← Finset.sum_mul, sum_sampleWeight_eq_one hx, one_mul]

/-- The normalized version of the expectation identity in Lemma 2.2. -/
theorem expected_normalized_sample_edges (H : RGraph r V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    (∑ f : I → V, sampleWeight x f * ((r.factorial : ℝ) * (H.samplePullback f).edges.card)) =
      ((Fintype.card I).descFactorial r : ℝ) * H.polynomial x := by
  calc
    (∑ f : I → V, sampleWeight x f * ((r.factorial : ℝ) * (H.samplePullback f).edges.card)) =
        (r.factorial : ℝ) * ∑ f : I → V, sampleWeight x f * (H.samplePullback f).edges.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ = _ := by
      rw [H.expected_sample_edges hx, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      ring

/-- The polynomial upper bound from Lemma 2.2, in its exact falling-factorial
normalization. -/
theorem polynomial_le_of_normalized_sample_bound (H : RGraph r V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) {d : ℝ} (hr : r ≤ Fintype.card I)
    (hb : ∀ f : I → V, (r.factorial : ℝ) * (H.samplePullback f).edges.card ≤
      d * (Fintype.card I : ℝ) ^ r) :
    H.polynomial x ≤ d * (Fintype.card I : ℝ) ^ r /
      ((Fintype.card I).descFactorial r : ℝ) := by
  have hc : (0 : ℝ) < (Fintype.card I).descFactorial r := by
    exact_mod_cast Nat.descFactorial_pos.mpr hr
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm, ← H.expected_normalized_sample_edges (I := I) hx]
  calc
    (∑ f : I → V, sampleWeight x f * ((r.factorial : ℝ) * (H.samplePullback f).edges.card)) ≤
        ∑ f : I → V, sampleWeight x f * (d * (Fintype.card I : ℝ) ^ r) := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_left (hb f) (sampleWeight_nonneg hx.1 f)
    _ = _ := by rw [← Finset.sum_mul, sum_sampleWeight_eq_one hx, one_mul]

theorem lagrangian_le_of_normalized_sample_bound (H : RGraph r V) {d : ℝ}
    (hd : 0 ≤ d) (hr : r ≤ Fintype.card I)
    (hb : ∀ f : I → V, (r.factorial : ℝ) * (H.samplePullback f).edges.card ≤
      d * (Fintype.card I : ℝ) ^ r) :
    H.lagrangian ≤ d * (Fintype.card I : ℝ) ^ r /
      ((Fintype.card I).descFactorial r : ℝ) := by
  cases isEmpty_or_nonempty V
  · rw [lagrangian_of_isEmpty]
    positivity
  · apply H.lagrangian_le
    intro x hx
    exact H.polynomial_le_of_normalized_sample_bound hx hr hb

section PushforwardSamples

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq V] in
/-- Pushing each independent draw forward is the same as sampling from the
pushed vertex weights. This identity is algebraic and needs no positivity. -/
theorem sum_sampleWeight_pushforward (f : V → W) (x : V → ℝ) (F : (I → W) → ℝ) :
    (∑ g : I → V, sampleWeight x g * F (f ∘ g)) =
      ∑ h : I → W, sampleWeight (pushWeight f x) h * F h := by
  have hprod (h : I → W) : sampleWeight (pushWeight f x) h =
      ∑ g : I → V, if f ∘ g = h then sampleWeight x g else 0 := by
    unfold sampleWeight pushWeight
    simp_rw [Finset.sum_filter]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Fintype.prod_ite_zero]
    have hiff : (∀ i, f (g i) = h i) ↔ f ∘ g = h := ⟨funext, fun hh i => congrFun hh i⟩
    simp only [hiff]
  symm
  simp_rw [hprod, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp [ite_mul]

omit [Fintype V] [DecidableEq I] [Fintype W] in
theorem tupleRange_comp (f : V → W) (g : I → V) :
    tupleRange (f ∘ g) = (tupleRange g).image f := by simp [tupleRange, Finset.image_image]

omit [Fintype W] in
theorem tupleRange_mem_samplePullback_iff (H : RGraph r W) (f : V → W) (g : Fin r → V) :
    tupleRange g ∈ (H.samplePullback f).edges ↔ tupleRange (f ∘ g) ∈ H.edges := by
  rw [mem_samplePullback, tupleRange_comp]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    have hle : (tupleRange g).card ≤ r := (Finset.card_image_le).trans_eq (by simp)
    have hge : r ≤ (tupleRange g).card := by
      calc
        r = ((tupleRange g).image f).card := (H.uniform _ h).symm
        _ ≤ (tupleRange g).card := Finset.card_image_le
    exact le_antisymm hle hge

/-- Exact polynomial identity for a complete blow-up with arbitrary fibers. -/
theorem polynomial_samplePullback (H : RGraph r W) (f : V → W) (x : V → ℝ) :
    (H.samplePullback f).polynomial x = H.polynomial (pushWeight f x) := by
  rw [← edgeSampleMass_eq_polynomial, ← edgeSampleMass_eq_polynomial]
  have h := sum_sampleWeight_pushforward (I := Fin r) f x
    (fun g => if tupleRange g ∈ H.edges then 1 else 0)
  simpa only [edgeSampleMass, tupleRange_mem_samplePullback_iff, mul_ite, mul_one, mul_zero] using h

end PushforwardSamples

end SingleSpectrum.RGraph
