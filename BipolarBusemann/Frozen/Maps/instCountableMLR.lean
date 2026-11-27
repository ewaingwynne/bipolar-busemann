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
public import BipolarBusemann.Frozen.Maps.MLR

/-!
# `instCountableMLR`: The class types `M_{ℓ,r}` are countable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The class types `M_{ℓ,r}` are countable.  Source: `paper.txt:L1179-1181`. -/
instance instCountableMLR (ℓ r : ℕ) : Countable (MLR ℓ r) := by
  have : ∀ n, Countable (Mnlr n ℓ r) := fun n => Finite.to_countable
  unfold MLR
  infer_instance

end BipolarBusemann

end

end
