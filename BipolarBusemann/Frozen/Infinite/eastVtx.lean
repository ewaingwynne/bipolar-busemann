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
public import BipolarBusemann.Frozen.Infinite.lrEntry

/-!
# `eastVtx`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `i`-th vertex (`i ≥ 0`) of the boundary of `M_{0,∞}` going east from `λ_0^-`: `λ_0^-` for `i = 0`
and the terminal vertex of the `(i-1)`-st edge of the lower-right boundary `{λ_0} ∪ β_0^R` for `i ≥ 1`;
so `eastVtx ζ 1 = λ_0^+`.  All boundary vertices are listed (`paper.txt:L868-876`, `paper.txt:L372`). -/
def eastVtx (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some (endId ζ 0 false)
  | i + 1 => (lrEntry ζ i).bind fun e => edgeEnd ζ e true

end BipolarBusemann

end

end
