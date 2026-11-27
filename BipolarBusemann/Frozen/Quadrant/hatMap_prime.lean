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
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.leftOutHalf
public import BipolarBusemann.Frozen.Infinite.SideEdgesHalf
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.ballOfSub
public import BipolarBusemann.Frozen.Quadrant.betaEdgesHalf

/-!
# `hatMap'`: The complementary map `M̂'_{n,∞}` of `M_{n,∞}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The complementary map `M̂'_{n,∞}` of `M_{n,∞}` (`paper.txt:L2148-2170`, S4-Q1) for `ζ = shiftSeq ξ n`: the
vertices and edges of `M_{n,∞}` lying weakly to the left of `β_n^L ∪ β_n`, including the edges of `β_n^L` and `β_n`,
which are flagged missing (the edges of `β_n^L` are missing in `M_{n,∞}`; those of `β_n` are flagged missing by the
convention of S4-Q1); rooted at the tail dart of the first edge `β_n(1)` of its right boundary.  `none` if `β_n(1)`
does not exist or the limit does not. -/
def hatMap' (ζ : ℕ → Step) : Option LocalMap :=
  (leftOutHalf ζ (endId ζ 0 false)).bind fun e0 =>
    ballOfSub ζ (SideEdgesHalf ζ (betaEdgesHalf ζ) true) (betaEdgesHalf ζ) e0

end BipolarBusemann

end

end
