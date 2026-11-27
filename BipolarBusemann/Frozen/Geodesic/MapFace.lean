/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `MapFace`: The faces of a finite map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The faces of a finite map: the `faceSucc`-orbits of darts.  Source: `paper.txt:L176-181, L1274-1279`. -/
def MapFace {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : Type :=
  CombinatorialMap.FaceQuotient M.toCombinatorialMap

end BipolarBusemann

end

end
