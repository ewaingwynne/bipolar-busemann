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
public import BipolarBusemann.Frozen.Infinite.eastVtx
public import BipolarBusemann.Frozen.Infinite.leftBdyVtx

/-!
# `firstCutIdx`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The positions `(i, j)` of the first cut vertex `c ≠ λ̂_0^-` of the quadrant map built from `ζ`, in the order
that respects the orientations of the boundary paths: `i ≥ 1` least such that the `i`-th vertex of the left
boundary is a cut vertex, and `j` least such that the `j`-th vertex of the right boundary is that vertex;
`none` if there is no cut vertex (`paper.txt:L1925-1931`). -/
def firstCutIdx (ζ : ℕ → Step) : Option (ℕ × ℕ) := by
  classical
  exact if h : ∃ i, 1 ≤ i ∧ ∃ j v, leftBdyVtx ζ i = some v ∧ eastVtx ζ j = some v then
    some (Nat.find h, Nat.find (show ∃ j v, leftBdyVtx ζ (Nat.find h) = some v ∧ eastVtx ζ j = some v from
      (Nat.find_spec h).2))
  else none

end BipolarBusemann

end

end
