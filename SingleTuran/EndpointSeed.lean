/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointSeedAssembly
public import SingleTuran.EndpointSeedEstimates

/-! # The proved endpoint interval with fixed collision bounds

The finite Li--Liu--Mubayi templates, their localization and error bounds,
the common compact maximum, and the symbolic and asymptotic interval
arguments give the endpoint seed required by the main manuscript.
-/

@[expose] public section

namespace SingleTuran.Endpoint

/-- The actual finite 10-uniform templates, all with collision bounds
`(15,3)`, approximate a nontrivial interval immediately above `alpha 10`. -/
theorem endpoint_seed : EndpointSeed :=
  endpointSeed_of_actual_estimates seedTenGraph_maximizer_localization
    seedTenGraph_lagrangian_estimate

end SingleTuran.Endpoint
