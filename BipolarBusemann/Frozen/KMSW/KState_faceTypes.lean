/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.KState

/-!
# `KState.faceTypes`: The face types of the recorded faces
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The face types of the recorded faces: the `i`-th face has type `(|left boundary|, |right boundary|)
= (y + 1, x + 1)` for the `i`-th face step `(-x, y)` (S1 convention 2, `paper.txt:L598-600`), counting
missing edges with their reference orientation (S1-P4).  This, not the carrier `faceType`, is the face
type of a stage map with missing edges. -/
def KState.faceTypes (s : KState) : List (ℕ × ℕ) := s.faces.map fun rl => (rl.2.length, rl.1.length)

end BipolarBusemann

end

end
