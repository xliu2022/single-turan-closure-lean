/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.TransferAnalysis
public import Mathlib.Topology.Order.Compact

/-! # The two-parameter Lagrangian transfer operation

The operation in Section 4 is defined here as the supremum of its actual
polynomial objective on `[0,1]`.  Compactness proves that this is a maximum;
the explicit formula is then proved by differentiating the polynomial.
-/

@[expose] public section

namespace SingleTuran

open Set Filter Function
open scoped Topology

/-- The polynomial whose maximum defines the transfer operation. -/
def thetaObjective (d : ℕ) (b c x : ℝ) : ℝ :=
  b * x ^ d + (d : ℝ) * c * (1 - x) * x ^ (d - 1)

/-- The transfer operation, defined by its optimization problem. -/
noncomputable def theta (d : ℕ) (b c : ℝ) : ℝ :=
  sSup (thetaObjective d b c '' Icc 0 1)

theorem continuous_thetaObjective (d : ℕ) (b c : ℝ) :
    Continuous (thetaObjective d b c) := by
  unfold thetaObjective
  fun_prop

theorem thetaObjective_one (d : ℕ) (b c : ℝ) :
    thetaObjective d b c 1 = b := by simp [thetaObjective]

theorem thetaObjective_le_theta (d : ℕ) (b c : ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 1) : thetaObjective d b c x ≤ theta d b c :=
  le_csSup (isCompact_Icc.bddAbove_image (continuous_thetaObjective d b c).continuousOn)
    (mem_image_of_mem _ hx)

theorem theta_le {d : ℕ} {b c M : ℝ}
    (hM : ∀ x ∈ Icc 0 1, thetaObjective d b c x ≤ M) : theta d b c ≤ M := by
  apply csSup_le (Nonempty.image _ (nonempty_Icc.mpr (by norm_num)))
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- In particular, the supremum in the definition is attained. -/
theorem theta_maximum_exists (d : ℕ) (b c : ℝ) :
    ∃ x ∈ Icc 0 1, theta d b c = thetaObjective d b c x := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (continuous_thetaObjective d b c).continuousOn
  exact ⟨x, hx, le_antisymm (theta_le (fun _ hy => hmax hy))
    (thetaObjective_le_theta d b c hx)⟩

theorem theta_eq_of_isMax {d : ℕ} {b c x : ℝ} (hx : x ∈ Icc 0 1)
    (hmax : ∀ y ∈ Icc 0 1, thetaObjective d b c y ≤ thetaObjective d b c x) :
    theta d b c = thetaObjective d b c x :=
  le_antisymm (theta_le hmax) (thetaObjective_le_theta d b c hx)

/-- Joint continuity, including on the diagonal where the formula changes. -/
theorem continuous_theta (d : ℕ) : Continuous (fun p : ℝ × ℝ => theta d p.1 p.2) := by
  apply isCompact_Icc.continuous_sSup
  unfold thetaObjective
  fun_prop

theorem continuous_theta_left (d : ℕ) (c : ℝ) : Continuous (fun b => theta d b c) :=
  (continuous_theta d).comp (continuous_id.prodMk continuous_const)

theorem continuous_theta_right (d : ℕ) (b : ℝ) : Continuous (theta d b) :=
  (continuous_theta d).comp (continuous_const.prodMk continuous_id)

theorem monotone_theta_left (d : ℕ) (c : ℝ) : Monotone (fun b => theta d b c) := by
  intro b₁ b₂ hb
  apply theta_le
  intro x hx
  refine le_trans ?_ (thetaObjective_le_theta d b₂ c hx)
  unfold thetaObjective
  exact add_le_add (mul_le_mul_of_nonneg_right hb (pow_nonneg hx.1 _)) le_rfl

theorem monotone_theta_right (d : ℕ) (b : ℝ) : Monotone (theta d b) := by
  intro c₁ c₂ hc
  apply theta_le
  intro x hx
  refine le_trans ?_ (thetaObjective_le_theta d b c₂ hx)
  unfold thetaObjective
  gcongr
  · exact pow_nonneg hx.1 _
  · exact sub_nonneg.mpr hx.2

theorem le_theta (d : ℕ) (b c : ℝ) : b ≤ theta d b c := by
  simpa only [thetaObjective_one] using thetaObjective_le_theta d b c (by simp : (1 : ℝ) ∈ Icc 0 1)

theorem hasDerivAt_thetaObjective {d : ℕ} (hd : 2 ≤ d) (b c x : ℝ) :
    HasDerivAt (thetaObjective d b c)
      ((d : ℝ) * x ^ (d - 2) *
        (((d : ℝ) - 1) * c - ((d : ℝ) * c - b) * x)) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h := (((hasDerivAt_id x).pow (2 + k)).const_mul b).add
    ((((hasDerivAt_const x 1).sub (hasDerivAt_id x)).mul
      ((hasDerivAt_id x).pow (2 + k - 1))).const_mul (((2 + k : ℕ) : ℝ) * c))
  convert h using 1
  · ext y
    simp only [thetaObjective, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    ring
  · have hs₁ : 2 + k - 1 = k + 1 := by omega
    have hs₂ : 2 + k - 2 = k := by omega
    simp only [hs₁, hs₂, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, Pi.sub_apply, Pi.pow_apply, id_eq, mul_one, zero_sub]
    rw [pow_succ]
    ring

/-- If the first coefficient dominates the second, the maximum is at `x=1`. -/
theorem theta_eq_left {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ b) : theta d b c = b := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hmono : MonotoneOn (thetaObjective d b c) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_thetaObjective d b c).continuousOn
      (fun x _ => (hasDerivAt_thetaObjective hd b c x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_thetaObjective hd b c x).deriv]
    have hbracket : 0 ≤ ((d : ℝ) - 1) * c - ((d : ℝ) * c - b) * x := by
      have h₁ := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ d - 1) hc)
        (sub_nonneg.mpr hx.2.le)
      have h₂ := mul_nonneg (sub_nonneg.mpr hcb) hx.1.le
      nlinarith
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx.1.le _)) hbracket
  have hmax : theta d b c = thetaObjective d b c 1 := by
    apply theta_eq_of_isMax (by simp)
    intro y hy
    exact hmono hy (by simp) hy.2
  simpa only [thetaObjective_one] using hmax

/-- The optimizing point when the second coefficient is larger. -/
noncomputable def thetaCritical (d : ℕ) (b c : ℝ) : ℝ :=
  (((d : ℝ) - 1) * c) / ((d : ℝ) * c - b)

theorem thetaCritical_mem_Ioo {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c) : thetaCritical d b c ∈ Ioo 0 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < c := lt_of_le_of_lt hb hbc
  have hden : 0 < (d : ℝ) * c - b := by nlinarith
  exact ⟨div_pos (mul_pos (by linarith) hc) hden,
    (div_lt_one hden).mpr (by nlinarith)⟩

theorem thetaObjective_critical {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c) :
    thetaObjective d b c (thetaCritical d b c) = c * thetaCritical d b c ^ (d - 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < c := lt_of_le_of_lt hb hbc
  have hden : (d : ℝ) * c - b ≠ 0 := ne_of_gt (by nlinarith)
  have heq : ((d : ℝ) * c - b) * thetaCritical d b c = ((d : ℝ) - 1) * c := by
    unfold thetaCritical
    field_simp [hden]
  have hpow : d = d - 1 + 1 := by omega
  have hxpow : thetaCritical d b c ^ d =
      thetaCritical d b c ^ (d - 1) * thetaCritical d b c := by
    calc
      _ = thetaCritical d b c ^ (d - 1 + 1) := congrArg (fun n => thetaCritical d b c ^ n) hpow
      _ = _ := pow_succ _ _
  unfold thetaObjective
  rw [hxpow]
  have heq' : b * thetaCritical d b c + (d : ℝ) * c * (1 - thetaCritical d b c) = c := by
    nlinarith
  calc
    _ = (b * thetaCritical d b c + (d : ℝ) * c * (1 - thetaCritical d b c)) *
      thetaCritical d b c ^ (d - 1) := by ring
    _ = _ := by rw [heq']

/-- The explicit formula is a consequence of the maximum definition. -/
theorem theta_formula {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c) :
    theta d b c = c * ((((d : ℝ) - 1) * c) / ((d : ℝ) * c - b)) ^ (d - 1) := by
  let z := thetaCritical d b c
  have hz : z ∈ Ioo 0 1 := thetaCritical_mem_Ioo hd hb hbc
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < c := lt_of_le_of_lt hb hbc
  have hden : 0 < (d : ℝ) * c - b := by nlinarith
  have hz_eq : ((d : ℝ) * c - b) * z = ((d : ℝ) - 1) * c := by
    dsimp [z, thetaCritical]
    field_simp [ne_of_gt hden]
  have hmono : MonotoneOn (thetaObjective d b c) (Icc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_thetaObjective d b c).continuousOn
      (fun x _ => (hasDerivAt_thetaObjective hd b c x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_thetaObjective hd b c x).deriv]
    have hbracket : 0 ≤ ((d : ℝ) - 1) * c - ((d : ℝ) * c - b) * x := by
      have h := mul_le_mul_of_nonneg_left hx.2.le hden.le
      nlinarith
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx.1.le _)) hbracket
  have hanti : AntitoneOn (thetaObjective d b c) (Icc z 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_thetaObjective d b c).continuousOn
      (fun x _ => (hasDerivAt_thetaObjective hd b c x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_thetaObjective hd b c x).deriv]
    have hbracket : ((d : ℝ) - 1) * c - ((d : ℝ) * c - b) * x ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left hx.1.le hden.le
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (pow_nonneg (hz.1.le.trans hx.1.le) _)) hbracket
  have hmax : theta d b c = thetaObjective d b c z := by
    apply theta_eq_of_isMax ⟨hz.1.le, hz.2.le⟩
    intro x hx
    rcases le_total x z with hxz | hzx
    · exact hmono ⟨hx.1, hxz⟩ ⟨hz.1.le, le_rfl⟩ hxz
    · exact hanti ⟨le_rfl, hz.2.le⟩ ⟨hzx, hx.2⟩ hzx
  rw [hmax, thetaObjective_critical hd hb hbc]
  rfl

/-- On the increasing branch, rescaling reduces the operation to `upsilon`. -/
theorem theta_eq_mul_upsilon {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) (hbc : b ≤ c) :
    theta d b c = c * upsilon d (b / c) := by
  rcases hbc.eq_or_lt with hbc | hbc
  · subst b
    rw [theta_eq_left hd hc.le le_rfl, div_self (ne_of_gt hc), upsilon_one hd, mul_one]
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hden : (d : ℝ) * c - b ≠ 0 := ne_of_gt (by nlinarith)
    have hdiv : b / c < 1 := (div_lt_one hc).mpr hbc
    have hden' : (d : ℝ) - b / c ≠ 0 := by linarith
    have hratio : (((d : ℝ) - 1) * c) / ((d : ℝ) * c - b) =
        ((d : ℝ) - 1) / ((d : ℝ) - b / c) := by
      field_simp [ne_of_gt hc, hden, hden']
    rw [theta_formula hd hb hbc, hratio]
    rfl

theorem lt_theta_of_lt {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c) : b < theta d b c := by
  have hc : 0 < c := lt_of_le_of_lt hb hbc
  rw [theta_eq_mul_upsilon hd hc hb hbc.le]
  have hdiv : b / c < 1 := (div_lt_one hc).mpr hbc
  calc
    b = c * (b / c) := by field_simp
    _ < c * upsilon d (b / c) :=
      mul_lt_mul_of_pos_left (lt_upsilon hd (div_nonneg hb hc.le) hdiv) hc

theorem theta_lt_right {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c) : theta d b c < c := by
  have hc : 0 < c := lt_of_le_of_lt hb hbc
  rw [theta_eq_mul_upsilon hd hc hb hbc.le]
  have hdiv : b / c < 1 := (div_lt_one hc).mpr hbc
  simpa only [mul_one] using mul_lt_mul_of_pos_left (upsilon_lt_one hd hdiv) hc

theorem theta_le_right {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b ≤ c) : theta d b c ≤ c := by
  rcases hbc.eq_or_lt with hbc | hbc
  · subst b
    exact (theta_eq_left hd hb le_rfl).le
  · exact (theta_lt_right hd hb hbc).le

theorem theta_mapsTo_interval {d : ℕ} (hd : 2 ≤ d) (c : ℝ) :
    MapsTo (fun b => theta d b c) (Icc 0 c) (Icc 0 c) := by
  intro b hb
  exact ⟨hb.1.trans (le_theta d b c), theta_le_right hd hb.1 hb.2⟩

theorem theta_iterate_mem_interval {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hb : b ∈ Icc 0 c) (n : ℕ) :
    (fun x => theta d x c)^[n] b ∈ Icc 0 c :=
  (theta_mapsTo_interval hd c).iterate n hb

theorem monotone_theta_iterates (d : ℕ) (b c : ℝ) :
    Monotone (fun n : ℕ => (fun x => theta d x c)^[n] b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact le_theta d _ c

/-- Iteration in the first argument from any point of `[0,c]` tends to `c`. -/
theorem tendsto_theta_iterates {d : ℕ} (hd : 2 ≤ d) {b c : ℝ}
    (hb : b ∈ Icc 0 c) :
    Tendsto (fun n : ℕ => (fun x => theta d x c)^[n] b) atTop (𝓝 c) := by
  let u : ℕ → ℝ := fun n => (fun x => theta d x c)^[n] b
  have hmono : Monotone u := monotone_theta_iterates d b c
  have hmem : ∀ n, u n ∈ Icc 0 c := theta_iterate_mem_interval hd hb
  have hbdd : BddAbove (range u) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hmem n).2
  let l : ℝ := ⨆ n, u n
  have hlim : Tendsto u atTop (𝓝 l) := tendsto_atTop_ciSup hmono hbdd
  have hl : l ∈ Icc 0 c := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hmem)
  have hfixed : theta d l c = l := isFixedPt_of_tendsto_iterate hlim
    (continuous_theta_left d c).continuousAt
  have hlc : l = c := by
    apply le_antisymm hl.2
    by_contra hn
    have hlt := lt_theta_of_lt hd hl.1 (lt_of_not_ge hn)
    rw [hfixed] at hlt
    exact lt_irrefl _ hlt
  simpa only [hlc] using hlim

/-- A finite number of repetitions reaches any prescribed endpoint below `c`. -/
theorem exists_theta_iterate_above {d : ℕ} (hd : 2 ≤ d) {b c t : ℝ}
    (hb : b ∈ Icc 0 c) (ht : t < c) :
    ∃ n : ℕ, t < (fun x => theta d x c)^[n] b :=
  ((tendsto_order.1 (tendsto_theta_iterates hd hb)).1 t ht).exists

/-- One overlap step, in the form needed for finite propagation. -/
theorem interval_extension_of_theta {d : ℕ}
    {C : Set ℝ} {a v c : ℝ} (hav : a ≤ v)
    (hseed : Icc a v ⊆ C)
    (hmap : MapsTo (fun b => theta d b c) (Icc a v) C)
    (hoverlap : theta d a c ≤ v) : Icc a (theta d v c) ⊆ C := by
  intro x hx
  by_cases hxv : x ≤ v
  · exact hseed ⟨hx.1, hxv⟩
  · have hvx : v < x := lt_of_not_ge hxv
    obtain ⟨b, hb, rfl⟩ := intermediate_value_Icc hav
      (continuous_theta_left d c).continuousOn ⟨hoverlap.trans hvx.le, hx.2⟩
    exact hmap hb

/-- The closed-set form of repeated interval propagation.  Its finite-stage
counterpart follows by stopping at `exists_theta_iterate_above`. -/
theorem interval_extension_of_theta_closed {d : ℕ} (hd : 2 ≤ d)
    {C : Set ℝ} (hC : IsClosed C) {a v c : ℝ}
    (ha : 0 ≤ a) (hav : a ≤ v) (hvc : v ≤ c)
    (hseed : Icc a v ⊆ C)
    (hmap : MapsTo (fun b => theta d b c) (C ∩ Icc 0 c) C)
    (hoverlap : theta d a c ≤ v) : Icc a c ⊆ C := by
  let u : ℕ → ℝ := fun n => (fun b => theta d b c)^[n] v
  have hvI : v ∈ Icc 0 c := ⟨ha.trans hav, hvc⟩
  have hmem : ∀ n, u n ∈ Icc 0 c := theta_iterate_mem_interval hd hvI
  have hmono : Monotone u := monotone_theta_iterates d v c
  have hvu : ∀ n, v ≤ u n := fun n => by
    simpa only [u, Function.iterate_zero, id_eq] using hmono (Nat.zero_le n)
  have hau : ∀ n, a ≤ u n := fun n => hav.trans (hvu n)
  have hu : ∀ n, Icc a (u n) ⊆ C := by
    intro n
    induction n with
    | zero => simpa only [u, Function.iterate_zero, id_eq] using hseed
    | succ n ih =>
      simpa only [u, Function.iterate_succ_apply'] using
        interval_extension_of_theta (hau n) ih
          (fun b hb => hmap ⟨ih hb, ha.trans hb.1, hb.2.trans (hmem n).2⟩)
          (hoverlap.trans (hvu n))
  have hlim : Tendsto u atTop (𝓝 c) := tendsto_theta_iterates hd hvI
  have hcC : c ∈ C := hC.mem_of_tendsto hlim
    (Eventually.of_forall (fun n => hu n ⟨hau n, le_rfl⟩))
  intro x hx
  rcases hx.2.eq_or_lt with h | h
  · simpa only [h] using hcC
  · obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).1 x h).exists
    exact hu n ⟨hx.1, hn.le⟩

end SingleTuran
