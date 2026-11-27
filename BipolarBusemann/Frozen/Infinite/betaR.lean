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
public import BipolarBusemann.Frozen.Infinite.rightPathPlane

/-!
# `betaR`: `β_n^R(k)`, `k ≥ 1`: the `k`-th edge, following the orientation, of the rightmos
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `β_n^R(k)`, `k ≥ 1`: the `k`-th edge, following the orientation, of the rightmost directed path in
`M_{-∞,∞}` from `λ_n^+` to `∞`, as a time (`paper.txt:L957-963`). -/
def betaR (ξ : ℤ → Step) (n : ℤ) (k : ℕ+) : Option ℤ := rightPathPlane ξ ((k : ℕ) - 1) (n, true)

end BipolarBusemann

end

end
