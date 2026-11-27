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
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_leftIn
public import BipolarBusemann.Frozen.Infinite.planeLim

/-!
# `leftInPlane`: The time of the leftmost incoming edge at the vertex
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The time of the leftmost incoming edge at the vertex `[(j, σ)]` of `M_{-∞,∞}` (the first step of the
leftmost path from `-∞` to the vertex, `paper.txt:L324-333`). -/
def leftInPlane (ξ : ℤ → Step) (j : ℤ) (σ : Bool) : Option ℤ := planeLim KState.leftIn ξ j σ

end BipolarBusemann

end

end
