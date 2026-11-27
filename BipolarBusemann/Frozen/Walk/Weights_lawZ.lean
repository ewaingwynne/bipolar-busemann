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
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nu

/-!
# `Weights.lawZ`: The law of the two-sided walk increments
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The law of the two-sided walk increments: `ξ j = Z(j) - Z(j-1)` for `j ∈ ℤ`, i.i.d. with
distribution `ν`; the KMSW procedure depends only on the increments (`paper.txt:L697-698`,
`paper.txt:L711-712`). -/
def Weights.lawZ (W : Weights) : Measure (ℤ → Step) := Measure.infinitePi fun _ => W.nu

end BipolarBusemann

end

end
