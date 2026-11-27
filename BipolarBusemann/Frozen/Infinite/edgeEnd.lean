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
public import BipolarBusemann.Frozen.KMSW.ERec
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.stageN

/-!
# `edgeEnd`: The vertex id of the initial
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The vertex id of the initial (`σ = false`) or terminal (`σ = true`) vertex of the edge with id `e`
in the half-plane map built from `ζ` (eventual value of the edge record): `none` if the edge does not
exist.  Source: `paper.txt:L847-856`. -/
def edgeEnd (ζ : ℕ → Step) (e : ℕ) (σ : Bool) : Option ℕ :=
  evLim fun k => (stageN ζ k).E[e]?.map fun r => if σ then r.head else r.tail

end BipolarBusemann

end

end
