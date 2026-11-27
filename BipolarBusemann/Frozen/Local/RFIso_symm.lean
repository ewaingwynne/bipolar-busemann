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
# `RFIso.symm`: The inverse of an isomorphism of rooted flagged rotation systems
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The inverse of an isomorphism of rooted flagged rotation systems.  Source: `paper.txt:L927`. -/
def RFIso.symm {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    {A : RFMapOn D} {B : RFMapOn D'} (h : RFIso A B) : RFIso B A where
  e := h.e.symm
  edgeInv d := by rw [Equiv.symm_apply_eq, h.edgeInv, Equiv.apply_symm_apply]
  rot d := by rw [Equiv.symm_apply_eq, h.rot, Equiv.apply_symm_apply]
  missing d := by rw [h.missing, Equiv.apply_symm_apply]
  tail d := by rw [h.tail, Equiv.apply_symm_apply]
  root := by rw [Equiv.symm_apply_eq, h.root]

end BipolarBusemann

end

end
