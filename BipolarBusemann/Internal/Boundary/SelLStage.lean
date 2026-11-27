module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelLInit
public import BipolarBusemann.Internal.Boundary.BetaRBase

/-!
# Lemma 2.13, boundaries: the left selector (KL) along a run (packet IN3)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- **KL along a run.**  If `g, f` are consecutive in `UL (stageN ζ N)`, the leftmost incoming edge at
the tail of `f` is `g` in every stage `m ≥ N`. -/
theorem leftIn_after_stage (ζ : ℕ → Step) {N : ℕ} {X Y : List ℕ} {g f : ℕ}
    (hUL : (stageN ζ N).UL = X ++ g :: f :: Y) :
    ∀ m, N ≤ m → (stageN ζ m).leftIn ((stageN ζ N).edge f).tail = some g := by
  have hq : QExtra (stageN ζ N) := by
    rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  have h0 := LQ.init (good_stageN ζ N) hq hUL
  have key : ∀ m, N ≤ m → LQ (stageN ζ m) ((stageN ζ N).edge f).tail g := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h0
    | succ m hm ih => exact LQ.step (good_stageN ζ m) ih (ζ m)
  intro m hm
  exact (key m hm).leftIn

end KState

end BipolarBusemann

end
