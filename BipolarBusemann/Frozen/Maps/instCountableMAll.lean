/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.instFiniteMnlr
public import BipolarBusemann.Frozen.Maps.MAll

/-!
# `instCountableMAll`: The universal class type is countable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The universal class type is countable.  Source: `paper.txt:L1272-1285`. -/
instance instCountableMAll : Countable MAll := by
  have : ∀ n ℓ r, Countable (Mnlr n ℓ r) := fun n ℓ r => Finite.to_countable
  unfold MAll
  infer_instance

end BipolarBusemann

end

end
