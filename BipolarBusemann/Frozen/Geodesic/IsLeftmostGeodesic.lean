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
# `IsLeftmostGeodesic`: The leftmost XDP geodesic from the source to the sink of `M`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The leftmost XDP geodesic from the source to the sink of `M` (Definition 2.16,
`paper.txt:L1160-1167`; S2-P9): an XDP geodesic `P` such that every XDP geodesic lies weakly to the
right of `P`, i.e. all its darts lie in the closed right side of `P` (the region of faces to the right
of `P`, including `P`). -/
def IsLeftmostGeodesic {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (P : List (Fin N)) : Prop :=
  IsXDPGeodesic M X P ∧ ∀ Q, IsXDPGeodesic M X Q → ∀ d ∈ Q, d ∈ SideDarts M P false

end BipolarBusemann

end

end
