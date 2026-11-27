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
public import BipolarBusemann.Frozen.Walk.Zwalk

/-!
# `coneEvent`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The event `E(n, ℓ, r) = {Z(n - 1) = (ℓ - 1, -r + 1), (Z(j))_{0 ≤ j ≤ n-1} ⊆ [0, ∞) × [-r + 1, ∞)}`
of (2.3) (`paper.txt:L713-715`) for the walk `Z` with increments `ξ` and `Z(0) = 0`.  The conjunct
`1 ≤ n` is the paper's standing assumption `n ≥ 1` (so that `n - 1` is a time). -/
def coneEvent (n ℓ r : ℕ) : Set (ℤ → Step) :=
  {ξ | 1 ≤ n ∧ Zwalk ξ ((n : ℤ) - 1) = ((ℓ : ℤ) - 1, 1 - (r : ℤ)) ∧
    ∀ j : ℤ, 0 ≤ j → j ≤ (n : ℤ) - 1 → 0 ≤ (Zwalk ξ j).1 ∧ 1 - (r : ℤ) ≤ (Zwalk ξ j).2}

end BipolarBusemann

end

end
