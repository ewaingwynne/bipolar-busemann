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
public import BipolarBusemann.Frozen.Local.RFIso_refl
public import BipolarBusemann.Frozen.Local.RFIso_symm
public import BipolarBusemann.Frozen.Local.RFIso_trans

/-!
# `rfSetoid`: The isomorphism relation of rooted flagged rotation systems on all finite dart sets
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The isomorphism relation of rooted flagged rotation systems on all finite dart sets `Fin N`, as a setoid
(`iseqv` is proved from `RFIso.refl`, `RFIso.symm`, `RFIso.trans`).  Source: `paper.txt:L927`. -/
def rfSetoid : Setoid (Σ N : ℕ, RFMap N) where
  r A B := Nonempty (RFIso A.2 B.2)
  iseqv := ⟨fun _ => ⟨RFIso.refl _⟩, fun ⟨h⟩ => ⟨h.symm⟩, fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩

end BipolarBusemann

end

end
