/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.FinitePropagation
public import SingleTuran.LagrangianMesh

/-! # Propagation from a threefold initial interval

This is Proposition 4.3: the initial interval is the only hypothesis about
collision classes. The finite coefficient graphs, their ratios, overlap,
and finite stopping arguments are all supplied by proved constructions.
-/

@[expose] public section

namespace SingleTuran

open Set SingleSpectrum SingleSpectrum.RGraph

theorem wide_bc_interval_propagates_succ {s : ℕ} (hs : 2 ≤ s)
    (hseed : HasBCInterval (s + 1) (alpha (s + 1)) (3 * alpha (s + 1)))
    {β : ℝ} (hβ : β < 1) : HasBCInterval (s + 1) (alpha (s + 1)) β := by
  obtain ⟨m, n, F, hmono, hfirst, hlast, hratio⟩ := exists_coefficient_graph_mesh hs hβ
  have ha : 0 < alpha (s + 1) := alpha_pos (by omega)
  have has : 0 < alpha s := alpha_pos (by omega)
  have hp : (1 / 3 : ℝ) < upsilon (s + 1) 0 := one_third_lt_upsilon_zero (by omega)
  have harec := alpha_succ (by omega : 0 < s)
  have hfirst' : (F 0).lagrangian ≤ 3 * alpha (s + 1) := by
    rw [hfirst, harec]
    nlinarith
  have hscale : alpha (s + 1) ≤ upsilon (s + 1) 0 * (3 * alpha (s + 1)) := by
    nlinarith
  have hpos (i : Fin (m + 1)) : 0 < (F i).lagrangian := by
    have hlo := hmono.monotone (Fin.zero_le i)
    rw [hfirst] at hlo
    exact has.trans_le hlo
  exact bcInterval_propagate_finite_mesh hs (fun i => Fin (n i + 1)) F ha
    (by linarith) hseed hscale hfirst' hpos hratio hlast

/-- Proposition 4.3 at an arbitrary uniformity at least three. -/
theorem wide_bc_interval_propagates {d : ℕ} (hd : 3 ≤ d)
    (hseed : HasBCInterval d (alpha d) (3 * alpha d))
    {β : ℝ} (hβ : β < 1) : HasBCInterval d (alpha d) β := by
  have heq : d - 1 + 1 = d := by omega
  have hseed' : HasBCInterval (d - 1 + 1) (alpha (d - 1 + 1))
      (3 * alpha (d - 1 + 1)) := by simpa only [heq] using hseed
  simpa only [heq] using wide_bc_interval_propagates_succ (by omega : 2 ≤ d - 1) hseed' hβ

end SingleTuran
