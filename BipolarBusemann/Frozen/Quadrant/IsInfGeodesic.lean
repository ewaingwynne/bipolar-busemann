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
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarBusemann.Frozen.Infinite.edgeEnd
public import BipolarBusemann.Frozen.Infinite.IsActiveEdge
public import BipolarBusemann.Frozen.Infinite.HalfPlane
public import BipolarBusemann.Frozen.Infinite.instQuiverHalfPlane

/-!
# `IsInfGeodesic`: `p` is an infinite directed path in the half-plane map `M_{0,∞}` built from `ζ`, starting ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `p` is an infinite directed path in the half-plane map `M_{0,∞}` built from `ζ`, starting from the vertex `x`,
which is an XDP geodesic from `x` to `∞` (Definition 3.5, `paper.txt:L1586-1593`): `p n` is the id of the
`(n+1)`-st edge (the paper's `p(n+1)`, `n ≥ 0`), the edges are present, the first edge starts at `x`, consecutive
edges are consecutive, and for all `a ≤ b` the subpath `p|[a, b]` has length `b - a + 1` equal to `XDP(·, ·)` between
its endpoints in the quiver `HalfPlane ζ` (longest for LDP, shortest for SDP). -/
def IsInfGeodesic (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  edgeEnd ζ (p 0) false = some x ∧
  (∀ i, IsActiveEdge ζ (p i) ∧ edgeEnd ζ (p i) true = edgeEnd ζ (p (i + 1)) false) ∧
  ∀ a b : ℕ, a ≤ b → ∃ u v : ℕ, edgeEnd ζ (p a) false = some u ∧ edgeEnd ζ (p b) true = some v ∧
    XDPKind.dist (V := HalfPlane ζ) X u v = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)

end BipolarBusemann

end

end
