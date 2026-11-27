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
# `evLim`: The eventual value of a sequence of optional values
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The eventual value of a sequence of optional values: `some c` if `f k = some c` for all large `k`, and
`none` otherwise.  The value `c` is unique when it exists (the filter `atTop` is non-trivial), so no
choice is made.  It is the limit `k → ∞` of Definition 2.9 (the increasing union of the maps
`m_{a,k}`); `none` means that the object is not (yet, or ever) there.  Source: `paper.txt:L847-876`. -/
def evLim {α : Type*} (f : ℕ → Option α) : Option α := by
  classical
  exact if h : ∃ c, ∀ᶠ k in Filter.atTop, f k = some c then some h.choose else none

end BipolarBusemann

end

end
