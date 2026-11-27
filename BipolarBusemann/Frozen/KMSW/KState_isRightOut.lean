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
public import BipolarBusemann.Frozen.KMSW.KState_presentFwd
public import BipolarBusemann.Frozen.KMSW.KState_rightNb
public import BipolarBusemann.Frozen.KMSW.KState_isLeftOut

/-!
# `KState.isRightOut`: The present outgoing dart `d` is the rightmost outgoing dart at its vertex
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The present outgoing dart `d` is the rightmost outgoing dart at its vertex: the dart immediately to its
right is not a present outgoing dart, or the corner immediately to the right of `d` lies on the external
face (the face on the right of `d`, i.e. on the left of its reverse, is the external face).  Source:
`paper.txt:L316-333`; unreachable value on states violating `KState.wf`: `false`. -/
def KState.isRightOut (s : KState) (d : ℕ) : Bool :=
  s.presentFwd d && (decide ((d ^^^ 1) ∈ s.outerCycle) ||
    match s.rightNb d with | some n => n == d || !(s.presentFwd n) | none => false)

end BipolarBusemann

end

end
