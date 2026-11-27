/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_outerCycle
public import BipolarBusemann.Frozen.KMSW.KState_phi_opt
public import BipolarBusemann.Frozen.KMSW.KState_leftNb
public import BipolarBusemann.Frozen.KMSW.KState_presentBwd
public import BipolarBusemann.Frozen.KMSW.KState_isLeftOut

/-!
# `KState.isRightIn`: The present incoming dart `d` is the rightmost incoming edge at its vertex, seen along ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The present incoming dart `d` is the rightmost incoming edge at its vertex, seen along the direction of
travel: the dart immediately to its left is not a present incoming dart, or the face on the left of `d` is
the external face (`paper.txt:L324-333`); unreachable value on states violating `KState.wf`: `false`. -/
def KState.isRightIn (s : KState) (d : ℕ) : Bool :=
  s.presentBwd d && (decide (d ∈ s.outerCycle) ||
    match s.leftNb d with | some n => n == d || !(s.presentBwd n) | none => false)

end BipolarBusemann

end

end
