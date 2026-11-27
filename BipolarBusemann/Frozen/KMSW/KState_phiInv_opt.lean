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
public import BipolarBusemann.Frozen.KMSW.KState_cycles
public import BipolarBusemann.Frozen.KMSW.KState_phi_opt

/-!
# `KState.phiInv?`: The inverse `phi⁻¹` of the face permutation of the map of the state, as a partial ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The inverse `phi⁻¹` of the face permutation of the map of the state, as a partial function on darts
(`none` on darts in no cycle; total on well-formed states).  Source: `paper.txt:L573-587, L604-679`. -/
def KState.phiInv? (s : KState) (d : ℕ) : Option ℕ :=
  (s.cycles.find? (fun c => d ∈ c)).bind (fun c => (c.drop ((c.idxOf d + c.length - 1) % c.length)).head?)

end BipolarBusemann

end

end
