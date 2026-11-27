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
# `ZwalkN`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The one-sided walk `Z : ℕ → ℤ²` with `Z(0) = (0, 0)` and increments `Z(i+1) - Z(i) = (ζ i).vec`
(`paper.txt:L711-712`, `paper.txt:L932`). -/
def ZwalkN (ζ : ℕ → Step) (n : ℕ) : ℤ × ℤ := ∑ i ∈ Finset.range n, (ζ i).vec

end BipolarBusemann

end

end
