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
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.edgeEnd
public import BipolarBusemann.Frozen.Infinite.ulEntry

/-!
# `leftBdyVtx`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `i`-th vertex (`i ≥ 0`) of the left boundary of the quadrant map built from `ζ` (Definition 3.1,
S3-P5): `λ̂_0^-` for `i = 0`, and the terminal vertex of the `(i-1)`-st edge of the left boundary, i.e. of the
`(i-1)`-st entry of the upper-left boundaries `∂^L m_{0,j}` that stays for all large `j`
(`paper.txt:L1479-1485, L1536-1540`).  `none` if the path has fewer vertices. -/
def leftBdyVtx (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some (endId ζ 0 false)
  | i + 1 => (ulEntry ζ i).bind fun e => edgeEnd ζ e true

end BipolarBusemann

end

end
