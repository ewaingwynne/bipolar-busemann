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
# `MAll`: The universal class type of finite bipolar maps
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The universal class type of finite bipolar maps: all triples `(n, ℓ, r)` together with a class in
`M_{n,ℓ,r}`.  The finite pieces `M^L`, `M^R` of Lemma 2.19 and the beads of Definition 3.13 are
classes in this type (`paper.txt:L1272-1285`, `paper.txt:L1915-1917`). -/
def MAll : Type := Σ n ℓ r : ℕ, Mnlr n ℓ r

end BipolarBusemann

end

end
