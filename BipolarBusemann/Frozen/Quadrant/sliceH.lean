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
public import BipolarBusemann.Frozen.Maps.MapWM
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.LeftFacesHalf
public import BipolarBusemann.Frozen.Infinite.RightFacesHalf
public import BipolarBusemann.Frozen.Quadrant.coalescence_opt
public import BipolarBusemann.Frozen.Quadrant.sliceMap
public import BipolarBusemann.Frozen.Quadrant.qGeodY

/-!
# `sliceH`: The q-most XDP geodesic slice `H^q_k`, `k ≥ 1`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The q-most XDP geodesic slice `H^q_k`, `k ≥ 1` (Definition 4.11, `paper.txt:L2676-2680`): the faces of `M_{0,∞}` lying
between `P^q_{y_{k-1}}[1, θ_k^-]` and `P^q_{y_k}[1, θ_k]` (on the left of the first and on the right of the second
geodesic; (4.6): `θ_k^-`, `θ_k` the smallest numbers with `P_{y_{k-1}}(t + θ^-) = P_{y_k}(t + θ)`), with the vertices
and edges of the two segments; the external face is the face on the right of the first edge of `P^q_{y_{k-1}}`.
Unrooted class; `none` for `k = 0` (the paper defines `H_k` for `k ≥ 1`). -/
def sliceH (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℕ) : Option MapWM :=
  if 1 ≤ k then
    (qGeodY left X ζ (k - 1)).bind fun p => (qGeodY left X ζ k).bind fun q => (coalescence? p q).bind fun θ =>
      sliceMap ζ p q θ (LeftFacesHalf ζ (Set.range p) ∩ RightFacesHalf ζ (Set.range q)) (2 * p 0 + 1)
  else none

end BipolarBusemann

end

end
