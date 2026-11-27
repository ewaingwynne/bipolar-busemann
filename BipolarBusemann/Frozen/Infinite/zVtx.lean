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
public import BipolarBusemann.Frozen.Infinite.xWest
public import BipolarBusemann.Frozen.Infinite.leftVtxHalf

/-!
# `zVtx`: The vertices `z_k`, `k ∈ ℤ≥0`, of the leftmost directed path `β_{-1}^V` in `M_{0,∞}` from ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The vertices `z_k`, `k ∈ ℤ≥0`, of the leftmost directed path `β_{-1}^V` in `M_{0,∞}` from `x_{-1}` to
`∞`, labelled in directed order with `z_0 = x_{-1}` (`paper.txt:L441-444`); `none` if `x_{-1}` does not
exist.  `ζ` is the step sequence of `M_{0,∞}`; `x_{-1}` is the vertex of `xWest ζ 1`. -/
def zVtx (ζ : ℕ → Step) (k : ℕ) : Option ℕ := (xWest ζ 1).bind fun v => leftVtxHalf ζ v k

end BipolarBusemann

end

end
