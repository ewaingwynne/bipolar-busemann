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

/-!
# `walkPrefix`: The list of the increments `ξ 1, …, ξ k` of the walk, i.e
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The list of the increments `ξ 1, …, ξ k` of the walk, i.e. the restriction `Z|[0,k]` as a list of
steps (the argument of the KMSW procedure in Corollary 2.6 and Lemma 2.18; `paper.txt:L722-724`). -/
def walkPrefix (ξ : ℤ → Step) (k : ℕ) : List Step := (List.range k).map fun j => ξ ((j : ℤ) + 1)

end BipolarBusemann

end

end
