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

/-!
# `KState.phi?`: The face permutation `phi` of the map of the state
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The face permutation `phi` of the map of the state (`phi d` is the next dart on the boundary of
the face on the left of `d`; vertices are the cycles of `alpha ∘ phi⁻¹`, `alpha d = d xor 1`), as a
partial function on darts (`none` on darts in no cycle; on well-formed states `phi?` is total on
`{d < 2|E|}` and is a permutation).  Source: `paper.txt:L573-587, L604-679`. -/
def KState.phi? (s : KState) (d : ℕ) : Option ℕ :=
  (s.cycles.find? (fun c => d ∈ c)).bind (fun c => (c.drop ((c.idxOf d + 1) % c.length)).head?)

end BipolarBusemann

end

end
