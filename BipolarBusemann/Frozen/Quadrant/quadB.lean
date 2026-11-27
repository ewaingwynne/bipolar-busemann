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
# `quadB`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The event `B_n = {L̂(j) ≥ L̂(n) for all j ≥ n}` of (3.5) (`paper.txt:L1666-1669`), for the walk with
increments `ζ`. -/
def quadB (n : ℕ) : Set (ℕ → Step) := {ζ | ∀ j, n ≤ j → (ZwalkN ζ n).1 ≤ (ZwalkN ζ j).1}

end BipolarBusemann

end

end
