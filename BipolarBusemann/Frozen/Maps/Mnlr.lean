/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid

/-!
# `Mnlr`: The class type `M_{n,ℓ,r}` of Definition 1.3
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The class type `M_{n,ℓ,r}` of Definition 1.3: bipolar-oriented planar maps with `n` edges, `ℓ`
left and `r` right boundary edges, up to isomorphism (`paper.txt:L183-185`).  All elements are rigid
(S1-P3), so this is the set of maps of the paper. -/
def Mnlr (n ℓ r : ℕ) : Type := Quotient (isoSetoid n ℓ r)

end BipolarBusemann

end

end
