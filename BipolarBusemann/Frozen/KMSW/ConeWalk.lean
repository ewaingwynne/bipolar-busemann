/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.KMSW.IsConeWalk

/-!
# `ConeWalk`: The set of walks of Theorem 2.5
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The set of walks of Theorem 2.5 (`paper.txt:L702-706`): walks with increments in `I`, starting at
`(0, 0)`, ending at `(ℓ - 1, -r + 1)`, with `n - 1` steps, staying in `[0, ∞) × [-r + 1, ∞)`. -/
def ConeWalk (n ℓ r : ℕ) : Type := {w : List Step // IsConeWalk n ℓ r w}

end BipolarBusemann

end

end
