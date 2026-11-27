/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMapOn

/-!
# `RFMapOn.mirror`: The mirror image of a rooted flagged rotation system
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The mirror image of a rooted flagged rotation system: the rotation is inverted (counter-clockwise becomes
clockwise), the edge involution, the flags and the root are kept.  This is the action on combinatorial maps
of an orientation-reversing homeomorphism (Lemma 2.14, AUTO-4, `paper.txt:L1066-1075`). -/
def RFMapOn.mirror {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) : RFMapOn D :=
  { A with rot := A.rot⁻¹ }

end BipolarBusemann

end

end
