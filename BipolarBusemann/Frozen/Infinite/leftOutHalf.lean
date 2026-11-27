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
public import BipolarBusemann.Frozen.KMSW.KState_leftOut

/-!
# `leftOutHalf`: The id of the leftmost outgoing edge at the vertex `v` of the half-plane map `M_{0,∞}` ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The id of the leftmost outgoing edge at the vertex `v` of the half-plane map `M_{0,∞}` built from `ζ`
(the leftmost outgoing edge in the sense of `paper.txt:L316-333` and S1-Q2, as `k → ∞`): the eventual
value of `KState.leftOut`; `none` if there is none.  Source: `paper.txt:L316-333`, `paper.txt:L437-444`. -/
def leftOutHalf (ζ : ℕ → Step) (v : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).leftOut v

end BipolarBusemann

end

end
