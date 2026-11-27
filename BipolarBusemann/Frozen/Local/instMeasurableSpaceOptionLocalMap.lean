/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap

/-!
# `instMeasurableSpaceOptionLocalMap`: The discrete-on-`none` σ-algebra on `Option LocalMap`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The discrete-on-`none` σ-algebra on `Option LocalMap`: a set is measurable iff its preimage under `some` is
Borel (so `none` is an isolated point).  Needed for laws and independence of random variables with values
in `LocalMap` or `none`.  Source: `paper.txt:L927`. -/
instance instMeasurableSpaceOptionLocalMap : MeasurableSpace (Option LocalMap) where
  MeasurableSet' S := MeasurableSet (some ⁻¹' S)
  measurableSet_empty := MeasurableSet.empty
  measurableSet_compl S h := by simpa [Set.preimage_compl] using h.compl
  measurableSet_iUnion f h := by simpa [Set.preimage_iUnion] using MeasurableSet.iUnion h

end BipolarBusemann

end

end
