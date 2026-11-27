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
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.IsLeftPartOfRightmost

/-!
# `leftPartOfRightmost?`: `M^L` for the rightmost XDP geodesic as a function of the class `c`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `M^L` for the rightmost XDP geodesic as a function of the class `c`: `some x` when `x` is uniquely determined, `none`
otherwise (no default value; as `leftPart?`).  Source: `paper.txt:L1272-1285`. -/
def leftPartOfRightmost? (X : XDPKind) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : Option MAll := by
  classical
  exact if h : ∃! x : MAll, ∃ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c ∧ IsLeftPartOfRightmost X M x
    then some h.choose else none

end BipolarBusemann

end

end
