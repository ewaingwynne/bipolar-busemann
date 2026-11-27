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

/-!
# `KState.dartVtx`: The vertex id at which the dart `d` starts
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The vertex id at which the dart `d` starts (the tail of the edge for the forward dart `2e`, its head
for the reverse dart `2e + 1`).  Source: `paper.txt:L604-679`. -/
def KState.dartVtx (s : KState) (d : ℕ) : Option ℕ :=
  (s.E[d / 2]?).map fun e => if d % 2 == 0 then e.tail else e.head

end BipolarBusemann

end

end
