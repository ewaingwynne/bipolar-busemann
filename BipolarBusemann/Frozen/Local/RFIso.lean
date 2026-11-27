/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMapOn

/-!
# `RFIso`: An isomorphism of rooted flagged rotation systems
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- An isomorphism of rooted flagged rotation systems: a bijection of darts commuting with `edgeInv` and `rot`,
preserving both flags and the root.  Source: `paper.txt:L927` ([BG25, Def. 3.8], balls compared as rooted
directed planar maps). -/
structure RFIso {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (A : RFMapOn D) (B : RFMapOn D') where
  e : D ≃ D'
  edgeInv : ∀ d, e (A.edgeInv d) = B.edgeInv (e d)
  rot : ∀ d, e (A.rot d) = B.rot (e d)
  missing : ∀ d, A.missing d = B.missing (e d)
  tail : ∀ d, A.tail d = B.tail (e d)
  root : e A.root = B.root

end BipolarBusemann

end

end
