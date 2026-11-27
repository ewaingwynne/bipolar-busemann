module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GlueStepFace

/-!
# The step relation `kmapQ (s.step t) ≅ glue (kmapQ s) t` (packet K4b, deliverable 4)

`kmapQ_step`: for a reachable state `s` and an admissible step `t` (every east step, and a face step `(-x, y)`
with `x + 1 ≤ |UL|`), the marked map of `s.step t` is isomorphic to `glue (kmapQ s) t`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

variable {s : KState}

/-- **The step relation.** -/
theorem kmapQ_step (h : Good s) (t : Step) (ht : (kmapQ s h).Adm t) :
    Nonempty (QMap.QIso (kmapQ (s.step t) (h.step t))
      (QMap.glue (kmapQ s h) (kmapQ_noMissing h) t)) := by
  cases t with
  | east =>
    by_cases hUR : s.UR = []
    · exact kmapQ_step_east_b h hUR
    · obtain ⟨e, UR', hUR'⟩ := List.exists_cons_of_ne_nil hUR
      exact kmapQ_step_east_a h hUR'
  | face x y =>
    have hx : x + 1 ≤ s.UL.length := by
      have : x + 1 ≤ (kmapQ s h).UL.length := ht
      simpa [kmapQ_UL, fwdList] using this
    exact kmapQ_step_face h hx

end KState

end BipolarBusemann

end
