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
# `KState.presentFwd`: The dart `d` is a present
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The dart `d` is a present (non-missing) forward dart: `d = 2e` with `e` a non-missing edge.  Source: `paper.txt:L547-556, L604-679`. -/
def KState.presentFwd (s : KState) (d : ℕ) : Bool :=
  d % 2 == 0 && (s.E[d / 2]?.map ERec.missing == some false)

end BipolarBusemann

end

end
