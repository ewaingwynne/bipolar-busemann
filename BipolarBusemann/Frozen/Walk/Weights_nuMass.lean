/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_c

/-!
# `Weights.nuMass`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The mass `ν(s)` of a step `s ∈ I` by (1.8): `ν(1, -1) = c` and `ν(-x, y) = c · ω_{y+1, x+1}`
(`paper.txt:L248-251`). -/
def Weights.nuMass (W : Weights) : Step → ℝ≥0∞
  | .east => W.c
  | .face x y => W.c * (W.ω y.succPNat x.succPNat : ℝ≥0∞)

end BipolarBusemann

end

end
