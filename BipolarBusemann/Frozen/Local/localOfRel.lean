/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.RestrictRel
public import BipolarBusemann.Frozen.Local.LocalMap

/-!
# `localOfRel`: The point of `LocalMap` whose radius-`r` ball is related to the `r`-th class by `R r`, if ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The point of `LocalMap` whose radius-`r` ball is related to the `r`-th class by `R r`, if there is exactly
one such point; `none` otherwise (no choice, no default).  This is the extraction of an infinite rooted map
from its eventual balls (AUTO-6, AUTO-9).  Source: `paper.txt:L927`. -/
def localOfRel (R : ℕ → BallClass → Prop) : Option LocalMap := by
  classical
  exact if h : ∃! x : LocalMap, ∀ r, R r (x.1 r) then some h.choose else none

end BipolarBusemann

end

end
