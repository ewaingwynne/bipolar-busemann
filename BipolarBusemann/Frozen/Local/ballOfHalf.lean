/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.ballOfSub

/-!
# `ballOfHalf`: The infinite rooted half-plane map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The infinite rooted half-plane map `(M_{0,∞}, λ_0)` built from the step sequence `ζ` (Definition 2.9,
Definition 1.4, AUTO-3; `paper.txt:L847-876`, `paper.txt:L947-956`): all edges of the stages (the edges
`λ_k`, and the missing edges of its boundary `β_0^L`), rooted at the tail dart of `λ_0`.  For the quadrant
map (Definition 3.1, `paper.txt:L1455-1459`) take `ζ` distributed as `P̂_{(0,0)}`. -/
def ballOfHalf (ζ : ℕ → Step) : Option LocalMap := ballOfSub ζ Set.univ ∅ (lamId ζ 0)

end BipolarBusemann

end

end
