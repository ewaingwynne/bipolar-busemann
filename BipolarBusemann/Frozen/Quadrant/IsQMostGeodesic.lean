/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.SideEdgesHalf
public import BipolarBusemann.Frozen.Quadrant.IsInfGeodesic

/-!
# `IsQMostGeodesic`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `p` is the leftmost (`left = true`) or rightmost (`left = false`) XDP geodesic in `M_{0,∞}` from `x` to `∞`
(Definition 3.5, `paper.txt:L1586-1593`): an XDP geodesic such that every other XDP geodesic from `x` to `∞` lies
weakly to the right (resp. left) of `p`, i.e. all its edges lie in the closed right (resp. left) side of `p`
(`SideEdgesHalf`; every directed path from `x` is automatically to the left of the rightmost directed path from
`x`, so that clause of the definition is implied). -/
def IsQMostGeodesic (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  IsInfGeodesic X ζ x p ∧ ∀ p', IsInfGeodesic X ζ x p' → ∀ i, p' i ∈ SideEdgesHalf ζ (Set.range p) (!left)

end BipolarBusemann

end

end
