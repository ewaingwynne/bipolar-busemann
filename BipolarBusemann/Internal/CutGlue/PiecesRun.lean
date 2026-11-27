module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesSide

/-!
# The external face as a run of face successors (packet CG5, part 5a)

For a bipolar map the external face is `y, φ y, …, φ^(a+c-1) y` with the first `a` darts forward (the
upper-left arc, from the source to the sink) and the last `c` darts backward.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)} {side : Fin N → Bool}
  {s t : MapVertex M}

namespace CutSetup

variable (h : CutSetup M P side s t)

include h

theorem outer_run :
    ∃ (y : Fin N) (a c : ℕ), 0 < a ∧ 0 < c ∧
      (∀ d, M.IsOuter d ↔ ∃ i < a + c, M.toCombinatorialMap.faceSucc^[i] y = d) ∧
      (∀ i < a, M.tail (M.toCombinatorialMap.faceSucc^[i] y)) ∧
      (∀ j < c, ¬ M.tail (M.toCombinatorialMap.faceSucc^[a + j] y)) ∧
      dartTailVertex M y = s ∧
      dartTailVertex M (M.toCombinatorialMap.faceSucc^[a] y) = t := by
  obtain ⟨y, a, c, hy, hsh, hys, hyt, -, -⟩ := FaceShape.outer_shape h.bip h.src h.snk
  obtain ⟨ha, hc, hn, hT, hF⟩ := hsh
  refine ⟨y, a, c, ha, hc, fun d => ?_, hT, hF, hys, ?_⟩
  · rw [FaceShape.outer_iff_sameCycle hy d, CycleChanges.sameCycle_iff_exists_lt, hn]
  · have : M.toCombinatorialMap.faceSucc^[a] y =
        M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.faceSucc^[a - 1] y) := by
      rw [← Function.iterate_succ_apply' M.toCombinatorialMap.faceSucc, Nat.succ_eq_add_one,
        Nat.sub_add_cancel ha]
    rw [this, FaceShape.vtx_phi, hyt]

end CutSetup

end CutGlue

end BipolarBusemann

end
