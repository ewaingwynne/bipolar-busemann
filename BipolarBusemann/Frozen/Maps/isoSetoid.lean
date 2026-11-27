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
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep

/-!
# `isoSetoid`: The isomorphism relation on `Rep n ℓ r`, restricted from `dmapSetoid`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The isomorphism relation on `Rep n ℓ r`, restricted from `dmapSetoid`.  Source: `paper.txt:L183-185`. -/
def isoSetoid (n ℓ r : ℕ) : Setoid (Rep n ℓ r) :=
  Setoid.comap (fun M : Rep n ℓ r => (⟨2 * n, M.1⟩ : Σ N : ℕ, DirectedMapWithMissing (Fin N))) dmapSetoid

end BipolarBusemann

end

end
