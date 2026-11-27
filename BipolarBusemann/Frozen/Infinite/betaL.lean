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
public import BipolarBusemann.Frozen.Infinite.leftInPathPlane

/-!
# `betaL`: `β_n^L(k)`, `k ≥ 1`: the `k`-th edge, in the reverse direction, of the leftmost 
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `β_n^L(k)`, `k ≥ 1`: the `k`-th edge, in the reverse direction, of the leftmost directed path in
`M_{-∞,∞}` from `-∞` to `λ_n^-`, as a time (`paper.txt:L957-963`). -/
def betaL (ξ : ℤ → Step) (n : ℤ) (k : ℕ+) : Option ℤ := leftInPathPlane ξ ((k : ℕ) - 1) (n, false)

end BipolarBusemann

end

end
