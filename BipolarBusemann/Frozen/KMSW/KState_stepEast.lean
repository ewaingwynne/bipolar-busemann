/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.ERec
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge
public import BipolarBusemann.Frozen.KMSW.KState_active

/-!
# `KState.stepEast`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Step `(1, -1)` of Definition 2.3 (1) (`paper.txt:L617-660`): in case (a) (`UR` non-empty) the
missing edge of `UR` immediately east of the active edge becomes non-missing and active; in case (b)
a new active edge hangs off the head of the active edge (a new vertex), and is appended to `UL` and
`LR`. -/
def KState.stepEast (s : KState) : KState :=
  match s.UR with
  | e :: UR' =>
    { s with E := s.E.set e { s.edge e with missing := false }, UL := s.UL ++ [e], UR := UR' }
  | [] =>
    let e := s.E.length
    { s with E := s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩], nv := s.nv + 1,
             UL := s.UL ++ [e], LR := s.LR ++ [e] }

end BipolarBusemann

end

end
