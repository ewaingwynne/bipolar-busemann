/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.dmapSetoid
public import BipolarBusemann.Frozen.Maps.instFiniteDMap
public import BipolarBusemann.Frozen.Maps.MapWM

/-!
# `instCountableMapWM`: The class type of planar acyclic maps with missing edges is countable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The class type of planar acyclic maps with missing edges is countable.  Source: `paper.txt:L547-556`. -/
instance instCountableMapWM : Countable MapWM := by
  have : ∀ N, Countable (DirectedMapWithMissing (Fin N)) := fun N => Finite.to_countable
  unfold MapWM
  infer_instance

end BipolarBusemann

end

end
