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
public import BipolarBusemann.Frozen.KMSW.KState_rightNb
public import BipolarBusemann.Frozen.KMSW.KState_presentBwd
public import BipolarBusemann.Frozen.KMSW.KState_isLeftOut

/-!
# `KState.isLeftIn`: The present incoming dart `d`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The present incoming dart `d` (the reverse of a present edge into its vertex) is the leftmost incoming
edge at its vertex, seen along the direction of travel: the dart immediately to its right at the vertex is
not a present incoming dart, or the face on the left of the edge (on the right of `d`) is the external
face.  This is the leftmost-outgoing rule for the reversed orientation (`paper.txt:L324-333`: "performing
the procedure with the orientations reversed"); the leftmost path from `-∞` to a vertex travels west
(`paper.txt:L324-333`).  Unreachable value on states violating `KState.wf`: `false`. -/
def KState.isLeftIn (s : KState) (d : ℕ) : Bool :=
  s.presentBwd d && (decide ((d ^^^ 1) ∈ s.outerCycle) ||
    match s.rightNb d with | some n => n == d || !(s.presentBwd n) | none => false)

end BipolarBusemann

end

end
