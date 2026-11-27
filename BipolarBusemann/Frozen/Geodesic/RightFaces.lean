/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Geodesic.MapFace
public import BipolarBusemann.Frozen.Geodesic.faceOf
public import BipolarBusemann.Frozen.Geodesic.IsOuterFace
public import BipolarBusemann.Frozen.Geodesic.FaceAdj

/-!
# `RightFaces`: The non-external faces strictly on the right of the path `P`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The non-external faces strictly on the right of the path `P`: those reachable by dual adjacency
from a face on the left of a reversed dart of `P`.  Source: `paper.txt:L1274-1279`. -/
def RightFaces {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) : Set (MapFace M) :=
  {q | ¬ IsOuterFace M q ∧ ∃ d ∈ P, Relation.ReflTransGen (FaceAdj M P) (faceOf M (M.edgeInv d)) q}

end BipolarBusemann

end

end
