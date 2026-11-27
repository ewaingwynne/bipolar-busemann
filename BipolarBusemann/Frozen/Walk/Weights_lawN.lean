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
# `Weights.lawN`: The law of the one-sided walk increments
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The law of the one-sided walk increments: `ζ i = Z(i+1) - Z(i)` for `i ∈ ℕ`, i.i.d. with
distribution `ν` (`paper.txt:L711-712`, `paper.txt:L932`). -/
def Weights.lawN (W : Weights) : Measure (ℕ → Step) := Measure.infinitePi fun _ => W.nu

end BipolarBusemann

end

end
