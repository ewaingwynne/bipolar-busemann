/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_isRightOut
public import BipolarBusemann.Frozen.KMSW.KState_outDarts
public import BipolarBusemann.Frozen.KMSW.KState_leftOut

/-!
# `KState.rightOut`: The id of the rightmost outgoing edge at the vertex id `v` of the stage map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The id of the rightmost outgoing edge at the vertex id `v` of the stage map (`paper.txt:L316-333`);
`none` unless exactly one outgoing dart satisfies `isRightOut`. -/
def KState.rightOut (s : KState) (v : ℕ) : Option ℕ :=
  match (s.outDarts v).filter s.isRightOut with | [d] => some (d / 2) | _ => none

end BipolarBusemann

end

end
