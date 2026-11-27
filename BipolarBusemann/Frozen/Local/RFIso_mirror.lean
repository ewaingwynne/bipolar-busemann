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
public import BipolarBusemann.Frozen.Local.RFMapOn_mirror

/-!
# `RFIso.mirror`: An isomorphism of rooted flagged rotation systems is an isomorphism of their mirror images
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- An isomorphism of rooted flagged rotation systems is an isomorphism of their mirror images.  Source:
`paper.txt:L1066-1075`. -/
def RFIso.mirror {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    {A : RFMapOn D} {B : RFMapOn D'} (h : RFIso A B) : RFIso A.mirror B.mirror where
  e := h.e
  edgeInv := h.edgeInv
  rot d := by
    show h.e (A.rot⁻¹ d) = B.rot⁻¹ (h.e d)
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← h.rot]
    simp
  missing := h.missing
  tail := h.tail
  root := h.root

end BipolarBusemann

end

end
