/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.instFiniteDMap

/-!
# `instFiniteMnlr`: The class types `M_{n,ℓ,r}` are finite
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The class types `M_{n,ℓ,r}` are finite.  Source: `paper.txt:L183-185`. -/
instance instFiniteMnlr (n ℓ r : ℕ) : Finite (Mnlr n ℓ r) := by
  have : Finite (Rep n ℓ r) := Subtype.finite
  exact Quotient.finite _

end BipolarBusemann

end

end
