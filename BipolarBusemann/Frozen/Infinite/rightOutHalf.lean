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
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.KMSW.KState_rightOut

/-!
# `rightOutHalf`: The id of the rightmost outgoing edge at the vertex `v` of the half-plane map `M_{0,∞}` ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The id of the rightmost outgoing edge at the vertex `v` of the half-plane map `M_{0,∞}` built from
`ζ` (eventual value of `KState.rightOut`).  Source: `paper.txt:L316-333`. -/
def rightOutHalf (ζ : ℕ → Step) (v : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).rightOut v

end BipolarBusemann

end

end
