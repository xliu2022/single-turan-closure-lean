/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointGraphList
public import SingleTuran.EndpointTenCollision
public import SingleTuran.EndpointTenGroups

/-! # The actual finite endpoint templates and their uniform collision bound -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open SingleSpectrum SingleSpectrum.RGraph

local instance tenTemplatesDecidableEqReserveVertex (m : ℕ) : DecidableEq (ReserveVertex m) := inferInstance

local instance tenTemplatesDecidableEqFourVertex (m : ℕ) : DecidableEq (Vertex (ReserveVertex m)) :=
  inferInstanceAs (DecidableEq ((ReserveVertex m ⊕ ReserveVertex m) ⊕
    (ReserveVertex m ⊕ ReserveVertex m)))

def seedPairEmbedding (n : ℕ) (hn : 2*seedQ ≤ n) : SeedIndex × Bool ↪ Fin n :=
  pairIndexEmbedding n (by simpa only [card_seedIndex] using hn)

theorem seedPairEmbedding_successor (n : ℕ) (hn : 2*seedQ ≤ n) (j : SeedIndex) :
    seedPairEmbedding n hn (j, true) = finRotate n (seedPairEmbedding n hn (j, false)) :=
  pairIndexEmbedding_successor n _ j

def seedTenGraph (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 2*seedQ ≤ n) :
    RGraph 10 (TenVertex (Fin n) (ReserveVertex m)) :=
  tenGraph (finRotate n) (seedPairEmbedding n hn)
    (listedGraph (reserveCaterpillar ω m) (reserveRoot m hm))

theorem seedTenGraph_hasBoundedCollision (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : 2*seedQ ≤ n) : HasBoundedCollision (seedTenGraph ω m hm n hn) 15 3 :=
  tenGraph_hasBoundedCollision _ _ _ (listedGraph_commonCollision _ _)

end SingleTuran.Endpoint
