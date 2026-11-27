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
# `Step.vec`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The increment `(L, R) ∈ ℤ²` of a step: `east ↦ (1, -1)`, `face x y ↦ (-x, y)`
(`paper.txt:L233-234`, `paper.txt:L533`). -/
def Step.vec : Step → ℤ × ℤ
  | .east => (1, -1)
  | .face x y => (-(x : ℤ), (y : ℤ))

end BipolarBusemann

end

end
