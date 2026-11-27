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
public import BipolarBusemann.Frozen.Quadrant.IsQMostGeodesic

/-!
# `qGeodFrom`: The q-most XDP geodesic in `M_{0,∞}` from the vertex `x` to `∞` as a function of `x`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The q-most XDP geodesic in `M_{0,∞}` from the vertex `x` to `∞` as a function of `x` (Definition 3.5):
`some p` when there is exactly one q-most geodesic (the paper shows it is unique and exists, Lemma 3.6,
Lemma 4.4), `none` otherwise; no default path. -/
def qGeodFrom (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) : Option (ℕ → ℕ) := by
  classical
  exact if h : ∃! p, IsQMostGeodesic left X ζ x p then some h.choose else none

end BipolarBusemann

end

end
