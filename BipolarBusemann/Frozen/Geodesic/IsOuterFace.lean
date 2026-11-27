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

/-!
# `IsOuterFace`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The external face.  Source: `paper.txt:L82, L1274-1279`. -/
def IsOuterFace {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (q : MapFace M) : Prop :=
  ∃ d, faceOf M d = q ∧ M.IsOuter d

end BipolarBusemann

end

end
