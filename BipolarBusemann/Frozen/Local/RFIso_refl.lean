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
public import BipolarBusemann.Frozen.Local.RFIso

/-!
# `RFIso.refl`: The identity isomorphism of a rooted flagged rotation system
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The identity isomorphism of a rooted flagged rotation system.  Source: `paper.txt:L927`. -/
def RFIso.refl {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) : RFIso A A where
  e := Equiv.refl D
  edgeInv _ := rfl
  rot _ := rfl
  missing _ := rfl
  tail _ := rfl
  root := rfl

end BipolarBusemann

end

end
