/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.IsSourceV
public import BipolarBusemann.Frozen.Maps.IsSinkV
public import BipolarBusemann.Frozen.Maps.IsBipolar

/-!
# `IsBead`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A bead (Definition 3.13, `paper.txt:L1915-1917`): a finite bipolar-oriented planar map (which has at
least one edge, as every `DirectedMapWithMissing (Fin N)` has a dart) whose left and right boundary
paths have no common vertices other than the source and the sink.  The left (right) boundary path is
the set of present edges whose forward dart (reverse dart) lies on the external face. -/
def IsBead {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : Prop :=
  IsBipolar M ∧ ∀ v : MapVertex M,
    (∃ d ∈ M.ulDarts, dartTailVertex M d = v ∨ dartHeadVertex M d = v) →
    (∃ d ∈ M.lrDarts, dartTailVertex M d = v ∨ dartHeadVertex M d = v) →
    IsSourceV M v ∨ IsSinkV M v

end BipolarBusemann

end

end
