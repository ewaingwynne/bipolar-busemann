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
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KIso

/-!
# `KReps`: The state `s` represents the class `c ∈ M_{n,ℓ,r}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The state `s` represents the class `c ∈ M_{n,ℓ,r}`: some representative of `c` is `KIso` to `s`
(Theorem 2.5: the map produced from a cone walk; `paper.txt:L702-708`). -/
def KReps {n ℓ r : ℕ} (s : KState) (c : Mnlr n ℓ r) : Prop :=
  ∃ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c ∧ Nonempty (KIso s M.1)

end BipolarBusemann

end

end
