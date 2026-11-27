module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PartsMembership
public import BipolarBusemann.Internal.CutGlue.ExampleOneEdge

/-!
# Non-vacuity of `IsMLRep` and `IsMRRep` (packet CG6)

The one-edge map has the single geodesic `[0]`; its right boundary is `[0]` reversed and its left
boundary is `[0]`, so it satisfies both `IsMLRep` and `IsMRRep` for every `XDPKind`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

theorem isMLRep_oneEdge (X : XDPKind) : IsMLRep X OneEdge.E := by
  refine ⟨[0], OneEdge.isXDPGeodesic_zero X, fun Q hQ => ?_, fun d => ?_⟩
  · have h0 := OneEdge.only_zero hQ
    have hl := isXDPGeodesic_length_eq OneEdge.isBipolar hQ (OneEdge.isXDPGeodesic_zero X)
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hl
    rw [h0 q (by simp)]
  · fin_cases d <;>
      simp [DirectedMapWithMissing.lrDarts, OneEdge.E, DirectedDistances.PlanarMap.CombinatorialMap.singleEdgeDirected,
        DirectedDistances.PlanarMap.CombinatorialMap.singleEdge]
    exact OneEdge.isOuter 1

theorem isMRRep_oneEdge (X : XDPKind) : IsMRRep X OneEdge.E := by
  refine ⟨[0], OneEdge.isXDPGeodesic_zero X, fun d => ?_⟩
  fin_cases d <;>
    simp [DirectedMapWithMissing.ulDarts, OneEdge.E, DirectedDistances.PlanarMap.CombinatorialMap.singleEdgeDirected,
      DirectedDistances.PlanarMap.CombinatorialMap.singleEdge]
  exact OneEdge.isOuter 0

end CutGlue

end BipolarBusemann

end
