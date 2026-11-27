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
public import BipolarBusemann.Frozen.KMSW.KState_edge
public import BipolarBusemann.Frozen.KMSW.KState_active
public import BipolarBusemann.Frozen.Infinite.stageN

/-!
# `endId`: The vertex id of the initial
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The vertex id of the initial (`σ = false`) or terminal (`σ = true`) vertex of `λ_k`, `k ≥ 0`, in the
maps built from `ζ`.  Vertex ids are persistent (vertices are never identified in `m_{0,k}`, `k → ∞`;
Lemma 2.7(3)).  Source: `paper.txt:L847-856`. -/
def endId (ζ : ℕ → Step) (k : ℕ) (σ : Bool) : ℕ :=
  let s := stageN ζ k
  if σ then (s.edge s.active).head else (s.edge s.active).tail

end BipolarBusemann

end

end
