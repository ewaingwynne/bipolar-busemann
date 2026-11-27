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
public import BipolarBusemann.Frozen.KMSW.KState_leftNb
public import BipolarBusemann.Frozen.Infinite.leftPathHalf

/-!
# `KState.rotIter?`: The `m`-fold iterate `rot^m d` of the rotation of the map of the state
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `m`-fold iterate `rot^m d` of the rotation of the map of the state (`rot = leftNb`), as a partial
function on darts (`none` if some intermediate dart is in no cycle).  Source: `paper.txt:L604-679`. -/
def KState.rotIter? (s : KState) : ℕ → ℕ → Option ℕ
  | 0, d => some d
  | m + 1, d => (s.rotIter? m d).bind s.leftNb

end BipolarBusemann

end

end
