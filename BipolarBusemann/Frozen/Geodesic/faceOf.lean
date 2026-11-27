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

/-!
# `faceOf`: The face on the left of the dart `d`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The face on the left of the dart `d`.  Source: `paper.txt:L176-181, L1274-1279`. -/
def faceOf {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (d : Fin N) : MapFace M := Quotient.mk _ d

end BipolarBusemann

end

end
