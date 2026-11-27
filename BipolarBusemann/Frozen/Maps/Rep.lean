/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.IsMnLR

/-!
# `Rep`: Representatives of `M_{n,ℓ,r}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Representatives of `M_{n,ℓ,r}`: bipolar maps on the dart set `Fin (2n)`.  Source: `paper.txt:L183-185`. -/
def Rep (n ℓ r : ℕ) : Type := {M : DirectedMapWithMissing (Fin (2 * n)) // IsMnLR n ℓ r M}

end BipolarBusemann

end

end
