module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RecoverBall
public import BipolarBusemann.Internal.Transport.RecoverStage
public import BipolarBusemann.Internal.Quadrant.InfGeodStable
public import BipolarBusemann.Internal.Quadrant.BeadAssemble

/-!
# Half-plane recovery (packet W1): the rules on the stages of the quadrant map

For `ζ` with `BeadGood ζ` and a cut stage `m` (`IsCut ζ m`) all edges of `stageN ζ m` are present, so the
flagged rotation system `halfA ζ m = kRF (stageN ζ m)` has the same rules as the flag-free map of the stage.
Soundness (`condH_sound`): if `CondH (halfA ζ m) ρ (n + 1) s` and `n + 2 ≤ m`, then `s = ζ n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Rule BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.Quadrant

/-- The forward dart of the edge `λ_j` in the stage `m` (`j ≤ m`). -/
def halfDart (ζ : ℕ → Step) (m j : ℕ) (h : j ≤ m) : Fin (2 * (stageN ζ m).E.length) :=
  ⟨2 * lamId ζ j, by have := KState.rl_lamId_lt_stage ζ h; omega⟩

/-- The rooted flagged rotation system of the stage `m`, rooted at the tail dart of `λ_0`. -/
def halfA (ζ : ℕ → Step) (m : ℕ) : RFMapOn (Fin (2 * (stageN ζ m).E.length)) :=
  kRF (stageN ζ m) (KState.good_stageN ζ m) (halfDart ζ m 0 (Nat.zero_le _))

theorem halfA_root (ζ : ℕ → Step) (m : ℕ) : (halfA ζ m).root = halfDart ζ m 0 (Nat.zero_le _) := rfl

theorem agree_kRF_ff {s : KState} (hs : KState.Good s) (hpres : ∀ e, e < s.E.length →
    (s.edge e).missing = false) (r0 : Fin (2 * s.E.length)) (j : ℕ) (hj : j < s.E.length) :
    Rule.Agree ((kRF s hs r0).withRoot ⟨2 * j, by omega⟩) (KState.ffMap s hs j hj) id := by
  refine ⟨rfl, fun x _ => rfl, fun x hx => ?_, fun x _ => rfl, fun x _ => rfl, Set.injOn_id _⟩
  show decide (x.1 % 2 = 0) = decide (x.1 % 2 = 0 ∧ (s.edge (x.1 / 2)).missing = false)
  have := hpres (x.1 / 2) (by have := x.2; omega)
  simp [this]

variable {ζ : ℕ → Step} {m : ℕ}

theorem succ_halfA (hpres : ∀ e, e < (stageN ζ m).E.length → ((stageN ζ m).edge e).missing = false)
    {j : ℕ} (hj : j < m) :
    Rule.succ ((halfA ζ m).withRoot (halfDart ζ m j hj.le)) =
      some (halfDart ζ m (j + 1) hj) := by
  have hag := agree_kRF_ff (KState.good_stageN ζ m) hpres (halfDart ζ m 0 (Nat.zero_le _)) (lamId ζ j)
    (KState.rl_lamId_lt_stage ζ hj.le)
  have h := hag.succ_eq
  have e := KState.rule_succ_stageN ζ hj
  have h' : Rule.succ (KState.ffMap (stageN ζ m) (KState.good_stageN ζ m) (lamId ζ j)
      (KState.rl_lamId_lt_stage ζ hj.le)) =
      Rule.succ ((kRF (stageN ζ m) (KState.good_stageN ζ m) (halfDart ζ m 0 (Nat.zero_le _))).withRoot
        ⟨2 * lamId ζ j, by have := KState.rl_lamId_lt_stage ζ hj.le; omega⟩) := by
    simpa using h
  exact h'.symm.trans e

theorem step_halfA (hpres : ∀ e, e < (stageN ζ m).E.length → ((stageN ζ m).edge e).missing = false)
    {j : ℕ} (hj0 : 0 < j) (hj : j < m) :
    Rule.step ((halfA ζ m).withRoot (halfDart ζ m j hj.le)) = some (ζ (j - 1)) := by
  have hag := agree_kRF_ff (KState.good_stageN ζ m) hpres (halfDart ζ m 0 (Nat.zero_le _)) (lamId ζ j)
    (KState.rl_lamId_lt_stage ζ hj.le)
  have h := hag.step_eq
  exact h.symm.trans (KState.rule_step_stageN ζ hj0 hj)

theorem iter_halfA (hpres : ∀ e, e < (stageN ζ m).E.length → ((stageN ζ m).edge e).missing = false)
    {k : ℕ} (hk : k ≤ m) :
    Rule.iter true (halfA ζ m) k = some (halfDart ζ m k hk) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih (by omega)
    show (Rule.iter true (halfA ζ m) k).bind _ = _
    rw [this]
    exact succ_halfA hpres (by omega)

/-- **Soundness.**  On a stage with all edges present, a chain read by `CondH` gives the step of the walk. -/
theorem condH_sound (hpres : ∀ e, e < (stageN ζ m).E.length → ((stageN ζ m).edge e).missing = false)
    {ρ n : ℕ} {s : Step} (hm : n + 2 ≤ m) (h : CondH (halfA ζ m) ρ (n + 1) s) : s = ζ n := by
  have h2 := h.2.2
  unfold Rule.stepOf at h2
  rw [iter_halfA hpres (by omega)] at h2
  have := step_halfA hpres (j := n + 1) (by omega) (by omega)
  simp only [Option.bind_some] at h2
  rw [this] at h2
  simpa using h2.symm

end BipolarBusemann.Internal.Section4.Recover

end

end
