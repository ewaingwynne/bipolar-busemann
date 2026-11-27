/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Geodesic.IsDartPath

/-!
# `IsDartPathFromTo`: `P` is a directed dart path from the vertex `s` to the vertex `t`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `P` is a directed dart path from the vertex `s` to the vertex `t` (the empty path only if `s = t`).  Source: `paper.txt:L112-117, L1159-1164`. -/
def IsDartPathFromTo {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (s t : MapVertex M)
    (P : List (Fin N)) : Prop :=
  IsDartPath M P ∧ (∀ d ∈ P.head?, dartTailVertex M d = s) ∧ (∀ d ∈ P.getLast?, dartHeadVertex M d = t) ∧
    (P = [] → s = t)

end BipolarBusemann

end

end
