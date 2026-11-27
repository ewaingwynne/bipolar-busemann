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

/-!
# `shiftSeq`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The increments `ξ (a + 1), ξ (a + 2), …` of a two-sided step sequence, as a one-sided sequence: the
increments of `Z|[a, ∞)` (`paper.txt:L847-856`, `paper.txt:L711-712`). -/
def shiftSeq (ξ : ℤ → Step) (a : ℤ) : ℕ → Step := fun i => ξ (a + i + 1)

end BipolarBusemann

end

end
