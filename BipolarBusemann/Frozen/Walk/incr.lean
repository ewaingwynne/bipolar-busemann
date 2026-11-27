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
public import BipolarBusemann.Frozen.Walk.Step_vec

/-!
# `incr`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The increment `Z(n) - Z(m) = ∑_{m < k ≤ n} ξ k` of the walk with increments `ξ` (`m ≤ n`).  Source: `paper.txt:L711-712`. -/
def incr (ξ : ℤ → Step) (m n : ℤ) : ℤ × ℤ := ∑ k ∈ Finset.Ioc m n, (ξ k).vec

end BipolarBusemann

end

end
