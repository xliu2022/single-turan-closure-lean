/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.FamilyDensityRealization

/-! # Exact completion target

This is the proposition to be proved, not a proof of it.  No declaration in
this file assumes or asserts an inhabitant of `MainTheoremStatement`.
-/

@[expose] public section

namespace SingleTuran

/-- The draft's main theorem for actual ordinary Turán densities. -/
def MainTheoremStatement : Prop :=
  ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    SingleSpectrum.closedSingleTuranSpectrum r = familyTuranSpectrum r ∧
    familyTuranSpectrum r = ({0} : Set ℝ) ∪ Set.Icc (alpha r) 1

end SingleTuran
