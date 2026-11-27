/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMap
public import BipolarBusemann.Frozen.Local.rfSetoid

/-!
# `BallClass`: The isomorphism classes of finite rooted flagged rotation systems
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The isomorphism classes of finite rooted flagged rotation systems ("ball classes"): the values of the
balls of the local topology.  Source: `paper.txt:L927` ([BG25, Def. 3.8]). -/
def BallClass : Type := Quotient rfSetoid

end BipolarBusemann

end

end
