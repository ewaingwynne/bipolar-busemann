/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `XDPKind`: The two extremal directed path problems `XDP ∈ {LDP, SDP}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The two extremal directed path problems `XDP ∈ {LDP, SDP}` (Definition 1.2, `paper.txt:L112-117`). -/
inductive XDPKind
  | ldp
  | sdp
  deriving DecidableEq, Repr

end BipolarBusemann

end

end
