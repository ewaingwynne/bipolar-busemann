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
public import BipolarBusemann.Frozen.Busemann.BusemannExists

/-!
# `BusemannExistsAlong`: The Busemann function of `M_{0,∞}` built from `ζ` along the vertices `{v k}_{k ∈ K}` ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The Busemann function of `M_{0,∞}` built from `ζ` along the vertices `{v k}_{k ∈ K}` exists in the sense of
Definition 1.5 (`BusemannExists`; `paper.txt:L356-371`), the vertices `v k`, `k ∈ K`, all existing (AUTO-8). -/
def BusemannExistsAlong (xdp : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (ζ : ℕ → Step) (v : ℤ → Option ℕ) : Prop :=
  ∃ u : ℤ → HalfPlane ζ, (∀ k ∈ K, v k = some (show ℕ from u k)) ∧ BusemannExists xdp K h0 u

end BipolarBusemann

end

end
