/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `Step`: A step of the encoding walk
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A step of the encoding walk: the set `I = {(1, -1)} ∪ {(-x, y) : x, y ∈ ℤ≥0}` of (1.6) and (2.1)
(`paper.txt:L233-234`, `paper.txt:L533`).  `east` is the step `(1, -1)` and `face x y` is the step
`(-x, y)`; `Step.vec` is the embedding into `ℤ²`. -/
inductive Step
  | east
  | face (x y : ℕ)
  deriving DecidableEq, Repr

end BipolarBusemann

end

end
