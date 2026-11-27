/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `RFMapOn`: A finite rooted flagged rotation system on an arbitrary finite dart type `D`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A finite rooted flagged rotation system on an arbitrary finite dart type `D`: the combinatorial data of a
rooted directed planar map possibly with missing edges (`edgeInv` exchanges the two darts of an edge, `rot`
is the counter-clockwise successor at the vertex), with the flag `missing` (both darts of a missing edge),
the flag `tail` (the tail dart of a present edge) and a root dart (the tail dart of the root edge in all uses).
Planarity and acyclicity are NOT part of the structure (a point of `LocalMap` may be non-planar); the flags
are consistent: missing darts are not tail darts, a present edge has exactly one tail dart.  This is the
carrier of the balls of the Benjamini-Schramm topology for directed planar maps (`paper.txt:L927`, [BG25,
Def. 3.8]; AUTO-6). -/
structure RFMapOn (D : Type) [Fintype D] [DecidableEq D] where
  edgeInv : Equiv.Perm D
  inv_invol : ∀ d, edgeInv (edgeInv d) = d
  inv_ne : ∀ d, edgeInv d ≠ d
  rot : Equiv.Perm D
  missing : D → Bool
  tail : D → Bool
  missing_inv : ∀ d, missing d = missing (edgeInv d)
  tail_missing : ∀ d, missing d = true → tail d = false
  tail_inv : ∀ d, missing d = false → tail d = !tail (edgeInv d)
  root : D

end BipolarBusemann

end

end
