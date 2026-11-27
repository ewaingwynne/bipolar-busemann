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
# `KState.faceCycle`: The `phi`-cycle of a recorded face with right boundary `rl.1`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `phi`-cycle of a recorded face with right boundary `rl.1` (forward darts) and left boundary
`rl.2` (traversed backwards, reversed).  Source: `paper.txt:L573-587, L661-678`. -/
def KState.faceCycle (rl : List ℕ × List ℕ) : List ℕ :=
  rl.1.map (2 * ·) ++ (rl.2.reverse.map (2 * · + 1))

end BipolarBusemann

end

end
