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
public import BipolarBusemann.Frozen.Infinite.llEntry

/-!
# `westVtx`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `i`-th vertex (`i ≥ 0`) of the boundary of `M_{0,∞}` going west from `λ_0^-`: the vertex `0 =
λ_0^-` for `i = 0`, and the initial vertex of the `(i-1)`-st edge of the left boundary `β_0^L` (counted
from the east) for `i ≥ 1`.  All boundary vertices are listed, also those without outgoing edge
(`paper.txt:L868-876`, `paper.txt:L372`). -/
def westVtx (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some (endId ζ 0 false)
  | i + 1 => (llEntry ζ i).bind fun e => edgeEnd ζ e false

end BipolarBusemann

end

end
