/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.dmapSetoid

/-!
# `MapWM`: The class type of finite planar maps with missing edges and an acyclic orientation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The class type of finite planar maps with missing edges and an acyclic orientation
(Definition 2.1; `paper.txt:L547-556`) up to isomorphism: planar (connected, Euler characteristic 2)
and acyclic `DirectedMapWithMissing (Fin N)`, `N` arbitrary.  The finite pieces `G_k`, `H_k` with
missing edges live in this type (and in `Option MapWM`).  A map without any dart (no edge) is not
representable in the carrier. -/
def MapWM : Type :=
  Quotient (Setoid.comap
    (Subtype.val : {M : Σ N : ℕ, DirectedMapWithMissing (Fin N) //
      M.2.toCombinatorialMap.IsPlanar ∧ M.2.IsAcyclic} → Σ N : ℕ, DirectedMapWithMissing (Fin N))
    dmapSetoid)

end BipolarBusemann

end

end
