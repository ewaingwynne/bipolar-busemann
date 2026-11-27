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
public import BipolarBusemann.Frozen.Infinite.HalfPlane
public import BipolarBusemann.Frozen.Infinite.instQuiverHalfPlane
public import BipolarBusemann.Frozen.Busemann.IsBusemann

/-!
# `BusemannAlong`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The Busemann function `U : K → ℤ` of the half-plane map `M_{0,∞}` built from `ζ` along the vertices `{v k}_{k ∈ K}`
(Definition 1.5, `paper.txt:L356-371`): the vertices `v k`, `k ∈ K`, all exist (`v k = some _`; this is the
presupposition of the enumeration `{x_k}_{k ∈ ℤ}`, AUTO-8) and `U` has the Busemann property (`IsBusemann`, AUTO-5)
along them in the quiver `HalfPlane ζ` of present edges. -/
def BusemannAlong (xdp : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (ζ : ℕ → Step) (v : ℤ → Option ℕ)
    (U : K → ℤ) : Prop :=
  ∃ u : ℤ → HalfPlane ζ, (∀ k ∈ K, v k = some (show ℕ from u k)) ∧ IsBusemann xdp K h0 u U

end BipolarBusemann

end

end
