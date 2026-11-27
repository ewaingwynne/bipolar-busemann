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

/-!
# `instMeasurableSpaceMnlr`: The discrete σ-algebra on the finite class type `M_{n,ℓ,r}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The discrete σ-algebra on the finite class type `M_{n,ℓ,r}`.  Source: `paper.txt:L183-185`. -/
instance instMeasurableSpaceMnlr (n ℓ r : ℕ) : MeasurableSpace (Mnlr n ℓ r) := ⊤

end BipolarBusemann

end

end
