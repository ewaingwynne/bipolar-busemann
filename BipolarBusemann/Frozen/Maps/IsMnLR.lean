/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen
public import BipolarBusemann.Frozen.Maps.IsBipolar

/-!
# `IsMnLR`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `M` is (a representative of) an element of `M_{n,ℓ,r}`: a bipolar map with `n` edges (`2n`
darts), left boundary length `ℓ` and right boundary length `r` (Definition 1.3, `paper.txt:L183-185`). -/
def IsMnLR (n ℓ r : ℕ) (M : DirectedMapWithMissing (Fin (2 * n))) : Prop :=
  IsBipolar M ∧ leftLen M = ℓ ∧ rightLen M = r

end BipolarBusemann

end

end
