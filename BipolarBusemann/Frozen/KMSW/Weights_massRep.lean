/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.weightRep

/-!
# `Weights.massRep`: The normalizing constant of the labelled representatives,
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

open Classical in
/-- The normalizing constant of the labelled representatives, `∑_{M ∈ Rep n ℓ r} ∏ ω^{f(M)}` in `ℝ≥0∞`. -/
def Weights.massRep (W : Weights) (n ℓ r : ℕ) : ℝ≥0∞ := ∑' M : Rep n ℓ r, (weightRep W.ω M : ℝ≥0∞)

end BipolarBusemann

end

end
