/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Geodesic.XDPKind

/-!
# `XDPKind.dist`: `XDP(a, b)` in a quiver (Definition 1.2, `paper.txt:L112-117`), via DLQG1's
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `XDP(a, b)` in a quiver (Definition 1.2, `paper.txt:L112-117`), via DLQG1's `ldp : WithBot ℕ∞`
(`⊥` if there is no path, `⊤` if the path lengths are unbounded; S1-P5) and `sdp : ℕ∞` (`⊤` if there
is no path), both viewed in `WithBot ℕ∞`. -/
def XDPKind.dist (X : XDPKind) {V : Type*} [Quiver V] (a b : V) : WithBot ℕ∞ :=
  match X with
  | .ldp => DirectedDistances.ldp a b
  | .sdp => ((DirectedDistances.sdp a b : ℕ∞) : WithBot ℕ∞)

end BipolarBusemann

end

end
