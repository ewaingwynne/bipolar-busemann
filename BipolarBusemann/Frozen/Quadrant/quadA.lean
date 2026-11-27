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
public import BipolarBusemann.Frozen.Walk.ZwalkN

/-!
# `quadA`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The event `A_n = {R̂(n) ≤ R̂(j) - 1 for all 0 ≤ j ≤ n - 1}` of (3.5) (`paper.txt:L1666-1669`): `R̂` reaches a
new strict minimum at time `n` (for `n = 0` the event is the whole space).  Written for the walk with
increments `ζ`. -/
def quadA (n : ℕ) : Set (ℕ → Step) := {ζ | ∀ j < n, (ZwalkN ζ n).2 ≤ (ZwalkN ζ j).2 - 1}

end BipolarBusemann

end

end
