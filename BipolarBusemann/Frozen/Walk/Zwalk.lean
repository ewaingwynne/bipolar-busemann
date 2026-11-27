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
public import BipolarBusemann.Frozen.Walk.incr

/-!
# `Zwalk`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The two-sided walk `Z = (L, R) : ℤ → ℤ²` with `Z(0) = (0, 0)` and `Z(j) - Z(j-1) = (ξ j).vec`
(`paper.txt:L711-712`). -/
def Zwalk (ξ : ℤ → Step) (n : ℤ) : ℤ × ℤ := if 0 ≤ n then incr ξ 0 n else -incr ξ n 0

end BipolarBusemann

end

end
