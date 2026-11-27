/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMap
public import BipolarBusemann.Frozen.Local.RFIso
public import BipolarBusemann.Frozen.Local.rfSetoid
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.RFMapOn_mirror
public import BipolarBusemann.Frozen.Local.RFIso_mirror

/-!
# `BallClass.mirror`: The mirror image of a ball class
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The mirror image of a ball class (well defined on isomorphism classes).  Source: `paper.txt:L1066-1075`. -/
def BallClass.mirror : BallClass → BallClass :=
  Quotient.map (sa := rfSetoid) (sb := rfSetoid) (fun A => ⟨A.1, A.2.mirror⟩) (fun _ _ ⟨h⟩ => ⟨h.mirror⟩)

end BipolarBusemann

end

end
