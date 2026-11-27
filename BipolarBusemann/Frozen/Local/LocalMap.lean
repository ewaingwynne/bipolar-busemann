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

/-!
# `LocalMap`: The space of rooted locally finite maps of the Benjamini-Schramm topology
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The space of rooted locally finite maps of the Benjamini-Schramm topology (AUTO-6, `paper.txt:L927`,
[BG25, Def. 3.8]): the sequences `(c r)_{r ≥ 0}` of radius-`r` stub-ball classes in which `c r` and `c (r+1)` are the
radius-`r` and radius-`(r+1)` balls of one finite rooted flagged rotation system.  There is no `none` point:
every point is the ball sequence of a rooted locally finite flagged rotation system.  It contains
non-planar points; planarity and acyclicity of a limit are separate statements. -/
def LocalMap : Type := {c : ℕ → BallClass // ∀ r, RestrictRel r (c r) (c (r + 1))}

end BipolarBusemann

end

end
