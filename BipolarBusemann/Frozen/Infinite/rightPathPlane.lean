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
public import BipolarBusemann.Frozen.Infinite.rightOutPlane
public import BipolarBusemann.Frozen.Infinite.leftPathPlane

/-!
# `rightPathPlane`: The times of the edges of the rightmost directed path in `M_{-∞,∞}` from `p` to `∞`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The times of the edges of the rightmost directed path in `M_{-∞,∞}` from `p` to `∞` (`paper.txt:L316-333`). -/
def rightPathPlane (ξ : ℤ → Step) : ℕ → ℤ × Bool → Option ℤ
  | 0, p => rightOutPlane ξ p.1 p.2
  | n + 1, p => (rightOutPlane ξ p.1 p.2).bind fun t => rightPathPlane ξ n (t, true)

end BipolarBusemann

end

end
