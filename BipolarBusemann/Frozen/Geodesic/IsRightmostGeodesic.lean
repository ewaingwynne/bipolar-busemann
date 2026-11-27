/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.IsXDPGeodesic
public import BipolarBusemann.Frozen.Geodesic.SideDarts

/-!
# `IsRightmostGeodesic`: The rightmost XDP geodesic from the source to the sink of `M`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The rightmost XDP geodesic from the source to the sink of `M` (Definition 2.16): every XDP geodesic
lies weakly to the left of `P`, i.e. in the closed left side of `P`.  Source: `paper.txt:L1159-1167`. -/
def IsRightmostGeodesic {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (P : List (Fin N)) : Prop :=
  IsXDPGeodesic M X P ∧ ∀ Q, IsXDPGeodesic M X Q → ∀ d ∈ Q, d ∈ SideDarts M P true

end BipolarBusemann

end

end
