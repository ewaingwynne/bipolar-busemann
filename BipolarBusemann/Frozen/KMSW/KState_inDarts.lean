/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.ERec
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_dartVtx
public import BipolarBusemann.Frozen.KMSW.KState_presentBwd

/-!
# `KState.inDarts`: The present incoming darts
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The present incoming darts (reverse darts of present edges) at the vertex id `v`.  Source:
`paper.txt:L316-333`. -/
def KState.inDarts (s : KState) (v : ℕ) : List ℕ :=
  (List.range (2 * s.E.length)).filter fun d => s.presentBwd d && s.dartVtx d == some v

end BipolarBusemann

end

end
