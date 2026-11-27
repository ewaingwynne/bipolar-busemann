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
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Quadrant.qGeodFrom

/-!
# `qGeod`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `P^q_{x_k}`, `k ∈ ℤ`: the q-most XDP geodesic in `M_{0,∞}` from the boundary vertex `x_k` to `∞`
(Lemma 4.4, `paper.txt:L2342-2349`); `left = true` for `q = L`.  `none` if `x_k` or the geodesic does not exist. -/
def qGeod (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℤ) : Option (ℕ → ℕ) :=
  (xk ζ k).bind (qGeodFrom left X ζ)

end BipolarBusemann

end

end
