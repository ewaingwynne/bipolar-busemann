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
public import BipolarBusemann.Frozen.Quadrant.qGeod
public import BipolarBusemann.Frozen.Quadrant.coalescence_opt
public import BipolarBusemann.Frozen.Quadrant.sliceMap

/-!
# `sliceG`: The q-most XDP geodesic slice `G^q_k`, `k ∈ ℤ`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The q-most XDP geodesic slice `G^q_k`, `k ∈ ℤ` (Definition 4.6, `paper.txt:L2484-2490`, S4-Q1): the faces of `M_{0,∞}`
lying between `P^q_{x_{k-1}}[1, θ_k^-]` and `P^q_{x_k}[1, θ_k]` (on the right of the first and on the left of the second
geodesic), with the vertices and edges of the two segments; the external face is the face on the left of the
first edge of `P^q_{x_{k-1}}`.  Unrooted class (the paper's statements are about the maps themselves). -/
def sliceG (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℤ) : Option MapWM :=
  (qGeod left X ζ (k - 1)).bind fun p => (qGeod left X ζ k).bind fun q => (coalescence? p q).bind fun θ =>
    sliceMap ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) (2 * p 0)

end BipolarBusemann

end

end
