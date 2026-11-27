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
public import BipolarBusemann.Frozen.KMSW.KState_leftNb

/-!
# `KState.isLeftOut`: The present outgoing dart `d` is the leftmost outgoing dart at its vertex
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The present outgoing dart `d` is the leftmost outgoing dart at its vertex (`paper.txt:L316-333`): the
dart immediately to its left is not a present outgoing dart (it is an incoming present dart, as in the
paper, or a missing dart, or `d` itself), or the corner immediately to the left of `d` lies on the
external face (the face on the left of `d` is the external face).  Missing darts and the external
corner are extremal and nothing is skipped (S1-Q2: at the boundary vertices of `M_{0,∞}` this is the
leftmost non-missing outgoing edge, which is the leftmost outgoing edge in `M_{-∞,∞}`).  Unreachable
value on states violating `KState.wf`: `false`. -/
def KState.isLeftOut (s : KState) (d : ℕ) : Bool :=
  s.presentFwd d && (decide (d ∈ s.outerCycle) ||
    match s.leftNb d with | some n => n == d || !(s.presentFwd n) | none => false)

end BipolarBusemann

end

end
