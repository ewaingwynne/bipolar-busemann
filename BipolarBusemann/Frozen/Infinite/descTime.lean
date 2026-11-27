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
public import BipolarBusemann.Frozen.Walk.ZwalkN

/-!
# `descTime`: The first strict descending ladder time after `t` of the first coordinate `L` of the walk ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The first strict descending ladder time after `t` of the first coordinate `L` of the walk with increments
`ζ`: the least `j > t` with `L(j) < L(t)`, if any (`paper.txt:L1401-1407`, (3.1)). -/
def descTime (ζ : ℕ → Step) (t : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ j, t < j ∧ (ZwalkN ζ j).1 < (ZwalkN ζ t).1 then some (Nat.find h) else none

end BipolarBusemann

end

end
