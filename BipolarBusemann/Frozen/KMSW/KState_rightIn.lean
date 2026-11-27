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
public import BipolarBusemann.Frozen.KMSW.KState_isRightIn
public import BipolarBusemann.Frozen.KMSW.KState_inDarts
public import BipolarBusemann.Frozen.KMSW.KState_leftOut

/-!
# `KState.rightIn`: The id of the rightmost incoming edge at the vertex id `v`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The id of the rightmost incoming edge at the vertex id `v` (`paper.txt:L324-333`); `none` unless
exactly one incoming dart satisfies `isRightIn`. -/
def KState.rightIn (s : KState) (v : ℕ) : Option ℕ :=
  match (s.inDarts v).filter s.isRightIn with | [d] => some (d / 2) | _ => none

end BipolarBusemann

end

end
