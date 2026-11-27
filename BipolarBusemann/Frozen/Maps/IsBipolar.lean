/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.IsSourceV
public import BipolarBusemann.Frozen.Maps.IsSinkV

/-!
# `IsBipolar`: A finite bipolar-oriented planar map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A finite bipolar-oriented planar map (Definition 1.1 with the convention of `paper.txt:L108-110`
and S1-P3): no missing edges, planar (connected, Euler characteristic 2), acyclic orientation,
exactly one source and exactly one sink, both on the external face (the vertex of some dart of the
external face).  Source and sink on the external face is a condition on the embedding. -/
structure IsBipolar {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : Prop where
  noMissing : ∀ d, ¬ M.missing d
  planar : M.toCombinatorialMap.IsPlanar
  acyclic : M.IsAcyclic
  exists_source : ∃ v, IsSourceV M v ∧ ∀ w, IsSourceV M w → w = v
  exists_sink : ∃ v, IsSinkV M v ∧ ∀ w, IsSinkV M w → w = v
  source_outer : ∀ v, IsSourceV M v → ∃ d, M.IsOuter d ∧ dartTailVertex M d = v
  sink_outer : ∀ v, IsSinkV M v → ∃ d, M.IsOuter d ∧ dartTailVertex M d = v

end BipolarBusemann

end

end
