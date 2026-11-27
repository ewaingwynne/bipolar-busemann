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
public import BipolarBusemann.Frozen.KMSW.KState_phiInv_opt

/-!
# `KState.leftNb`: The dart immediately to the left of `d` at its vertex, i.e
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The dart immediately to the left of `d` at its vertex, i.e. `rot d` (the next dart counter-clockwise;
`rot = edgeInv ∘ phi⁻¹`, the carrier convention `faceSucc = rot⁻¹ ∘ edgeInv`).  Source: `paper.txt:L316-333`. -/
def KState.leftNb (s : KState) (d : ℕ) : Option ℕ := (s.phiInv? d).map (· ^^^ 1)

end BipolarBusemann

end

end
