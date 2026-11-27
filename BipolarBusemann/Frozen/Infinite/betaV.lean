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
public import BipolarBusemann.Frozen.Infinite.leftPathPlane

/-!
# `betaV`: `β_n(k)`, `k ≥ 1`: the `k`-th edge of the leftmost directed path in `M_{-∞,∞}` f
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `β_n(k)`, `k ≥ 1`: the `k`-th edge of the leftmost directed path in `M_{-∞,∞}` from `λ_n^-` to `∞`,
as a time ((4.1), `paper.txt:L2105-2118`). -/
def betaV (ξ : ℤ → Step) (n : ℤ) (k : ℕ+) : Option ℤ := leftPathPlane ξ ((k : ℕ) - 1) (n, false)

end BipolarBusemann

end

end
