/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin

/-! # Fixed constants and a symbolic index for the auxiliary graph list

The sum type records the five blocks. No proof enumerates its billions of
elements. Finite sums are evaluated symbolically by their block cardinalities.
-/

@[expose] public section

namespace SingleTuran.Endpoint

def seedL : ℕ := 2^16
def seedM : ℕ := 20000*seedL
def seedQ : ℕ := 2*seedM+6*seedL+1

abbrev AuxiliaryIndex (L M : ℕ) :=
  Fin M ⊕ (Fin M ⊕ (Fin (5*L) ⊕ (Fin L ⊕ Fin 1)))

abbrev SeedIndex := AuxiliaryIndex seedL seedM

theorem card_auxiliaryIndex (L M : ℕ) :
    Fintype.card (AuxiliaryIndex L M) = 2*M+6*L+1 := by
  simp [AuxiliaryIndex]
  omega

theorem card_seedIndex : Fintype.card SeedIndex=seedQ := card_auxiliaryIndex _ _

theorem seedL_value : seedL=65536 := by norm_num [seedL]
theorem seedM_value : seedM=1310720000 := by norm_num [seedM, seedL]
theorem seedQ_value : seedQ=2621833217 := by norm_num [seedQ, seedM, seedL]

end SingleTuran.Endpoint
