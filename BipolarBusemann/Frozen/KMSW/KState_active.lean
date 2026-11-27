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
# `KState.active`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The active edge `λ_j`: the last edge of the upper-left boundary.  The value `0` for `UL = []`
is a total-function convention that is never reached on well-formed states (`KState.wf`).  Source: `paper.txt:L573-587, L604-679`. -/
def KState.active (s : KState) : ℕ := s.UL.getLast?.getD 0

end BipolarBusemann

end

end
