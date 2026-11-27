/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.Mnlr

/-!
# `MLR`: The set `M_{ℓ,r} = ∪_n M_{n,ℓ,r}` of Definition 2.17
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The set `M_{ℓ,r} = ∪_n M_{n,ℓ,r}` of Definition 2.17 (`paper.txt:L1179-1181`), as the disjoint
union over the size `n`. -/
def MLR (ℓ r : ℕ) : Type := Σ n : ℕ, Mnlr n ℓ r

end BipolarBusemann

end

end
