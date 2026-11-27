/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.KState

/-!
# `KState.outerCycle`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `phi`-cycle (face permutation cycle) of the external face as a list of darts:
`fwd(UL) ++ fwd(UR) ++ bwd(reversed LR) ++ bwd(reversed LL)` (S1 convention 2,
`paper.txt:L573-586`). -/
def KState.outerCycle (s : KState) : List ℕ :=
  s.UL.map (2 * ·) ++ s.UR.map (2 * ·) ++ (s.LR.reverse.map (2 * · + 1)) ++ (s.LL.reverse.map (2 * · + 1))

end BipolarBusemann

end

end
