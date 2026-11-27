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
public import BipolarBusemann.Frozen.KMSW.KState_phi_opt

/-!
# `KState.rightNb`: The dart immediately to the right of `d` at its vertex, i.e
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The dart immediately to the right of `d` at its vertex, i.e. `rot⁻¹ d = phi (d xor 1)`.  Source:
`paper.txt:L316-333`. -/
def KState.rightNb (s : KState) (d : ℕ) : Option ℕ := s.phi? (d ^^^ 1)

end BipolarBusemann

end

end
