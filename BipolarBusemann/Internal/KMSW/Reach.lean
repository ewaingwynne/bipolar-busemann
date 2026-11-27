module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.InvEast
public import BipolarBusemann.Internal.KMSW.InvFace

/-!
# KMSW procedure: `wf` along runs (packet K0, invariant I1)

`KState.wf` alone is not preserved by `step` (see `KState.wf_not_inductive`); the strengthening
`KState.Inv` is.  Hence `wf_step_of_inv`, `inv_runSteps`, `wf_runSteps`, and the "no default"
lemmas for reachable states.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- `wf` is not inductive on its own: a `wf` state with an edge in both `UR` and `LL`. -/
theorem wf_not_inductive : ∃ (s : KState) (t : Step), s.wf = true ∧ (s.step t).wf = false :=
  ⟨⟨[⟨0, 1, false⟩, ⟨1, 2, true⟩], 3, [0], [1], [0], [1], []⟩, .east, by decide, by decide⟩

theorem Inv.init : Inv KState.init := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp [KState.init, edge_def, ssV, urV, active, cycles, outerCycle]
  · decide
  · intro j e he
    rcases j with _ | j
    · simp at he; subst he; simp [KState.init, edge_def]
    · simp at he

theorem Inv.step {s : KState} (h : Inv s) (t : Step) : Inv (s.step t) := by
  cases t with
  | east =>
    show Inv s.stepEast
    cases hUR : s.UR with
    | nil => exact Inv.stepEast_nil h hUR
    | cons e UR' => exact Inv.stepEast_cons h hUR
  | face x y => exact Inv.stepFace h x y

theorem Inv.foldl (w : List Step) : ∀ {s : KState}, Inv s → Inv (w.foldl KState.step s) := by
  induction w with
  | nil => intro s h; exact h
  | cons t w ih => intro s h; exact ih (h.step t)

/-- Invariant I1 along runs: every reachable state satisfies `Inv`. -/
theorem inv_runSteps (w : List Step) : Inv (runSteps w) := (Inv.init).foldl w

/-- `wf` is preserved by `step` on states satisfying the invariant `Inv`. -/
theorem wf_step_of_inv {s : KState} (h : Inv s) (t : Step) : (s.step t).wf = true :=
  (wf_iff _).mpr (h.step t).wf

/-- `KState.wf (runSteps w)` for every word `w` (invariant I1). -/
theorem wf_runSteps (w : List Step) : (runSteps w).wf = true := (wf_iff _).mpr (inv_runSteps w).wf

theorem wf_init : KState.init.wf = true := (wf_iff _).mpr Inv.init.wf

end KState

end BipolarBusemann

end
