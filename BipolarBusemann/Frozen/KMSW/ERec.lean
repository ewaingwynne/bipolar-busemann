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
# `ERec`: An edge record of the KMSW state
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- An edge record of the KMSW state: the vertex ids of its tail and head (all edges, also missing
ones, carry the reference orientation west to east, S1-P4) and the flag `missing`.  Edge `e` has the
darts `2e` (forward: tail to head) and `2e + 1` (its reverse).  Source: `paper.txt:L604-679`. -/
structure ERec where
  tail : ℕ
  head : ℕ
  missing : Bool
  deriving DecidableEq, Repr

end BipolarBusemann

end

end
