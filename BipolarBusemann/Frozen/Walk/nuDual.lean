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
public import BipolarBusemann.Frozen.Walk.Step_swap
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep

/-!
# `nuDual`: The dual distribution `ν̃*` of a distribution `ν̃` on `I` of
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The dual distribution `ν̃*` of a distribution `ν̃` on `I` of (2.13): `ν̃*(-x, y) = ν̃(-y, x)`
(`paper.txt:L1060-1062`), the push-forward under `Step.swap`. -/
def nuDual (μ : Measure Step) : Measure Step := μ.map Step.swap

end BipolarBusemann

end

end
