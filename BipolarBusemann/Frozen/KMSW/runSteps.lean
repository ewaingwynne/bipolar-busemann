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
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_init
public import BipolarBusemann.Frozen.KMSW.KState_step

/-!
# `runSteps`: The state `m_{n}` obtained from the walk with the given list of increments, started at ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The state `m_{n}` obtained from the walk with the given list of increments, started at `m_0`
(Definition 2.3 for `Z|[0,n]`; the map depends only on the increments, `paper.txt:L697-698`). -/
def runSteps (l : List Step) : KState := l.foldl KState.step KState.init

end BipolarBusemann

end

end
