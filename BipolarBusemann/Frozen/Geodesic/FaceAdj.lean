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

/-!
# `FaceAdj`: Adjacency of non-external faces across an edge not on the path `P`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Adjacency of non-external faces across an edge not on the path `P`: the faces on the two sides
of an edge `{d, edgeInv d}` with neither dart in `P` (combinatorial dual graph avoiding `P` and the
external face).  Source: `paper.txt:L1274-1279`. -/
def FaceAdj {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (q q' : MapFace M) : Prop :=
  ∃ d, faceOf M d = q ∧ faceOf M (M.edgeInv d) = q' ∧ ¬ IsOuterFace M q ∧ ¬ IsOuterFace M q' ∧
    d ∉ P ∧ M.edgeInv d ∉ P

end BipolarBusemann

end

end
