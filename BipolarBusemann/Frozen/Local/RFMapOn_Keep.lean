/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMapOn
public import BipolarBusemann.Frozen.Local.RFMapOn_Reach

/-!
# `RFMapOn.Keep`: The darts kept in the radius-`r` stub ball
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The darts kept in the radius-`r` stub ball: all darts at vertices within distance `r` of the root, and the far
ends (stubs) of their edges.  Source: `paper.txt:L927` ([BG25, Def. 3.8]; AUTO-6). -/
def RFMapOn.Keep {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (r : ℕ) : Set D :=
  A.Reach r ∪ A.edgeInv '' A.Reach r

end BipolarBusemann

end

end
