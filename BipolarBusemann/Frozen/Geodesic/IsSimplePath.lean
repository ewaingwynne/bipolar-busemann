/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Geodesic.IsDartPath

/-!
# `IsSimplePath`: A simple directed dart path
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A simple directed dart path: a dart path whose successive vertices are pairwise distinct.  Source: `paper.txt:L112-117, L1159-1164`. -/
def IsSimplePath {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) : Prop :=
  IsDartPath M P ∧
    (P.map (dartTailVertex M) ++ (P.getLast?.map (dartHeadVertex M)).toList).Nodup

end BipolarBusemann

end

end
