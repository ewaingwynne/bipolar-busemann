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
public import BipolarBusemann.Frozen.KMSW.KState_cycles

/-!
# `KState.wf`: Decidable well-formedness of a state
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Decidable well-formedness of a state (the fencing predicate for the total-function conventions of
`KState.edge`, `KState.active`, `KState.stepFace`): `UL` is non-empty, all edge ids in the boundary
lists are `< |E|`, all endpoints `< nv`, `UL ∪ LR` consist of present and `UR ∪ LL` of missing edges, and
the cycles are nodup, pairwise disjoint and cover exactly the darts `< 2|E|`.  It holds on `init` and is
preserved by `step` (to be proved downstream); states reachable from `init` are well-formed.  Source: `paper.txt:L604-679`. -/
def KState.wf (s : KState) : Bool :=
  let nd := s.E.length
  let all := s.cycles.flatten
  decide (s.UL ≠ []) &&
  (s.UL ++ s.UR ++ s.LR ++ s.LL).all (· < nd) &&
  s.E.all (fun e => decide (e.tail < s.nv ∧ e.head < s.nv)) &&
  s.UL.all (fun e => !(s.edge e).missing) && s.LR.all (fun e => !(s.edge e).missing) &&
  s.UR.all (fun e => (s.edge e).missing) && s.LL.all (fun e => (s.edge e).missing) &&
  decide all.Nodup && decide (all.length = 2 * nd) && all.all (· < 2 * nd)

end BipolarBusemann

end

end
