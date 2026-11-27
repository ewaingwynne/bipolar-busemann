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
public import BipolarBusemann.Frozen.Walk.partSum

/-!
# `IsConeWalk`: The walks of Theorem 2.5 as a predicate on a list of steps
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The walks of Theorem 2.5 as a predicate on a list of steps: the walk has `n - 1` steps (so `n ≥ 1`),
starts at `(0, 0)`, ends at `(ℓ - 1, -r + 1)`, and stays in `[0, ∞) × [-r + 1, ∞)`
(`paper.txt:L702-706`; the `n - 1` of AU-carriers-2 is `w.length + 1 = n`, so `n = 0` is excluded
rather than read as `n = 1`). -/
def IsConeWalk (n ℓ r : ℕ) (w : List Step) : Prop :=
  w.length + 1 = n ∧ partSum w w.length = ((ℓ : ℤ) - 1, 1 - (r : ℤ)) ∧
    ∀ j ≤ w.length, 0 ≤ (partSum w j).1 ∧ 1 - (r : ℤ) ≤ (partSum w j).2

end BipolarBusemann

end

end
