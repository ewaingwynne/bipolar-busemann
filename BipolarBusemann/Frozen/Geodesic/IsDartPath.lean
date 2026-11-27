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
# `IsDartPath`: A directed dart path of the quiver of present directed edges of `M`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A directed dart path of the quiver of present directed edges of `M` (DLQG1 `mapQuiver`): a list of
present forward darts (Definition 2.1: missing edges are not oriented and are never used) in which
the head vertex of each dart is the tail vertex of the next.  Source: `paper.txt:L112-117, L1159-1164`. -/
def IsDartPath {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) : Prop :=
  (∀ d ∈ P, ¬ M.missing d ∧ M.tail d) ∧ P.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d')

end BipolarBusemann

end

end
