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
public import BipolarBusemann.Frozen.Walk.Step_vec

/-!
# `partSum`: The sum of the first `j` increments of a finite list of steps,
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The sum of the first `j` increments of a finite list of steps, `Z(j) - Z(0)` for the walk with
these increments (`paper.txt:L604-607`). -/
def partSum (w : List Step) (j : ℕ) : ℤ × ℤ := ((w.take j).map Step.vec).sum

end BipolarBusemann

end

end
