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
public import BipolarBusemann.Frozen.KMSW.KState_isLeftOut
public import BipolarBusemann.Frozen.KMSW.KState_outDarts

/-!
# `KState.leftOut`: The id of the leftmost outgoing edge at the vertex id `v` of the stage map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The id of the leftmost outgoing edge at the vertex id `v` of the stage map (`paper.txt:L316-333`):
`some e` if exactly one outgoing dart satisfies `isLeftOut` (this holds at every vertex with an outgoing
present edge on every reachable state, to be proved), `none` otherwise (never a default edge). -/
def KState.leftOut (s : KState) (v : ℕ) : Option ℕ :=
  match (s.outDarts v).filter s.isLeftOut with | [d] => some (d / 2) | _ => none

end BipolarBusemann

end

end
