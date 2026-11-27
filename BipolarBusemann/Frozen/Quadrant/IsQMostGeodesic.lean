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
public import BipolarBusemann.Frozen.Infinite.rightPathEdgesHalf
public import BipolarBusemann.Frozen.Infinite.leftPathEdgesHalf
public import BipolarBusemann.Frozen.Infinite.BetweenEdgesHalf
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
(Definition 3.5, `paper.txt:L1586-1598`), literally: an XDP geodesic such that every other XDP geodesic from `x` to `∞`
lies in the closed region to the right (resp. left) of `p` **and** to the left (resp. right) of the rightmost (resp.
leftmost) directed path from `x` to `∞` (`BetweenEdgesHalf`; both bounding paths included).  The barrier clause is
now explicit: it is not implied when `x` is off the external face (it is for starts on the external face), contrary to
the claim of the earlier version of this docstring. -/
def IsQMostGeodesic (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  IsInfGeodesic X ζ x p ∧ ∀ p', IsInfGeodesic X ζ x p' → ∀ i, p' i ∈
    BetweenEdgesHalf ζ (Set.range p) (if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x) (!left)

end BipolarBusemann

end

end
