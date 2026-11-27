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
public import BipolarBusemann.Frozen.Infinite.lrEntry

/-!
# `rightBdyEdges`: The edges of the first `j` edges of the right boundary `{λ̂_0} ∪ β̂^R` of the quadrant ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edges of the first `j` edges of the right boundary `{λ̂_0} ∪ β̂^R` of the quadrant map built from `ζ`
(the entries `lrEntry ζ 0, …, lrEntry ζ (j-1)`).  Source: `paper.txt:L1479-1485, L1536-1540`. -/
def rightBdyEdges (ζ : ℕ → Step) (j : ℕ) : Set ℕ := {e | ∃ j' < j, lrEntry ζ j' = some e}

end BipolarBusemann

end

end
