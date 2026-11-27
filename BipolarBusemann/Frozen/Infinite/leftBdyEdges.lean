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
public import BipolarBusemann.Frozen.Infinite.ulEntry

/-!
# `leftBdyEdges`: The edges of the first `i` edges of the left boundary of the quadrant map built from `ζ`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edges of the first `i` edges of the left boundary of the quadrant map built from `ζ` (the entries
`ulEntry ζ 0, …, ulEntry ζ (i-1)`).  Source: `paper.txt:L1479-1485, L1536-1540`. -/
def leftBdyEdges (ζ : ℕ → Step) (i : ℕ) : Set ℕ := {e | ∃ i' < i, ulEntry ζ i' = some e}

end BipolarBusemann

end

end
