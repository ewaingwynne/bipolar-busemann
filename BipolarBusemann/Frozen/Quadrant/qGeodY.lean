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
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Quadrant.qGeodFrom

/-!
# `qGeodY`: The q-most XDP geodesic from the vertex `y_k`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The q-most XDP geodesic from the vertex `y_k` (`k ≥ 0`) of `β_0^V` to `∞`, `Pyqk` of Lemma 4.10
(`paper.txt:L2624-2632`): `none` if `y_k` or the geodesic does not exist. -/
def qGeodY (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℕ) : Option (ℕ → ℕ) :=
  (yVtx ζ k).bind (qGeodFrom left X ζ)

end BipolarBusemann

end

end
