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
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.evLimBot
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.edgeTime

/-!
# `planeLim`: The time `j ∈ ℤ` of the edge selected by `f`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The time `j ∈ ℤ` of the edge selected by `f` (a function of a stage and a vertex id returning an edge
id) at the vertex `[(j, σ)]` of the whole-plane map `M_{-∞,∞}`: the edge id `f (m_{a,a+k}) v` is turned into
the time `a + i` of the edge `λ_{a+i}` having that id (so that different starts `a` are comparable), then
`k → ∞` (inner limit) and `a → -∞` (outer limit) are taken, in this order, as in Definition 2.9
(`paper.txt:L868-876`).  `none` if the limit does not exist or `f` selects no edge. -/
def planeLim (f : KState → ℕ → Option ℕ) (ξ : ℤ → Step) (j : ℤ) (σ : Bool) : Option ℤ :=
  evLimBot fun a => if a ≤ j then evLim (fun k =>
    (f (stage ξ a k) (endId (shiftSeq ξ a) (j - a).toNat σ)).bind fun e =>
      (edgeTime (shiftSeq ξ a) k e).map fun i => a + (i : ℤ)) else none

end BipolarBusemann

end

end
