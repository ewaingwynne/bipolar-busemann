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
public import BipolarBusemann.Frozen.Maps.MapWM

/-!
# `MapWM.mk`: The class in `MapWM` of the planar acyclic directed map with missing edges `M` on `Fin N`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The class in `MapWM` of the planar acyclic directed map with missing edges `M` on `Fin N`.  Source:
`paper.txt:L547-556`. -/
def MapWM.mk {N : ℕ} (M : DirectedMapWithMissing (Fin N))
    (h : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) : MapWM :=
  Quotient.mk _ ⟨⟨N, M⟩, h⟩

end BipolarBusemann

end

end
