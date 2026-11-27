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
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_stepEast
public import BipolarBusemann.Frozen.KMSW.KState_stepFace

/-!
# `KState.step`: One step of the KMSW procedure
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- One step of the KMSW procedure (Definition 2.3, `paper.txt:L604-679`).  `KState.step` is a total
function; its value on states that violate `KState.wf` is unspecified (no such state is reachable from
`KState.init`). -/
def KState.step (s : KState) : Step → KState
  | .east => s.stepEast
  | .face x y => s.stepFace x y

end BipolarBusemann

end

end
