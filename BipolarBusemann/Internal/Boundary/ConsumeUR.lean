module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.TimesEmb
public import BipolarBusemann.Frozen.Walk.ZwalkN

/-!
# Lemma 2.13, boundaries: consumption of the upper-right boundary (packet IN2, deterministic part)

`UR` evolves by east steps (pop the head, which becomes the new active edge) and face steps (prepend
`y` new ids).  Hence an edge at depth `p` of `UR (stageN ζ N)` is, at each later stage `N + m`, either
already activated (its id is `lamId ζ k`, `N < k ≤ N + m`) or still in `UR` at depth
`p + R(N+m) - R(N)`, where `R = (ZwalkN ζ ·).2`.  Consequently the edge is activated as soon as
`R(N+m) - R(N) ≤ -(p+1)`.
-/

@[expose] public section

namespace BipolarBusemann

open KState

theorem bdy_ZwalkN_succ (ζ : ℕ → Step) (n : ℕ) : ZwalkN ζ (n + 1) = ZwalkN ζ n + (ζ n).vec := by
  unfold ZwalkN; rw [Finset.sum_range_succ]

/-- Tracking an edge of `UR` along the run. -/
theorem ur_track (ζ : ℕ → Step) (N p e : ℕ) (hp : (stageN ζ N).UR[p]? = some e) :
    ∀ m : ℕ, (∃ k, N < k ∧ k ≤ N + m ∧ lamId ζ k = e) ∨
      ∃ q : ℕ, (q : ℤ) = p + (ZwalkN ζ (N + m)).2 - (ZwalkN ζ N).2 ∧
        (stageN ζ (N + m)).UR[q]? = some e := by
  intro m
  induction m with
  | zero => exact Or.inr ⟨p, by simp, hp⟩
  | succ m ih =>
    rcases ih with ⟨k, hk1, hk2, hk3⟩ | ⟨q, hq1, hq2⟩
    · exact Or.inl ⟨k, hk1, by omega, hk3⟩
    · have hsucc : stageN ζ (N + (m + 1)) = (stageN ζ (N + m)).step (ζ (N + m)) := rfl
      have hZ : ZwalkN ζ (N + (m + 1)) = ZwalkN ζ (N + m) + (ζ (N + m)).vec := bdy_ZwalkN_succ ζ _
      cases hz : ζ (N + m) with
      | east =>
        have hstep : (stageN ζ (N + m)).step (ζ (N + m)) = (stageN ζ (N + m)).stepEast := by
          rw [hz]; rfl
        cases hUR : (stageN ζ (N + m)).UR with
        | nil => rw [hUR] at hq2; simp at hq2
        | cons e0 UR' =>
          rw [hUR] at hq2
          rcases q with _ | q'
          · left
            have he0 : e0 = e := by simpa using hq2
            refine ⟨N + m + 1, by omega, by omega, ?_⟩
            rw [show lamId ζ (N + m + 1) = ((stageN ζ (N + m)).step (ζ (N + m))).active from
              lamId_succ ζ (N + m), hstep, active_stepEast_cons hUR, he0]
          · right
            refine ⟨q', ?_, ?_⟩
            · rw [hZ, hz] at *
              simp only [Step.vec, Prod.fst_add, Prod.snd_add] at *
              push_cast at *
              omega
            · rw [hsucc, hstep, (stepEast_cons_fields _ e0 UR' hUR).2.2.1]
              simpa using hq2
      | face x y =>
        have hstep : (stageN ζ (N + m)).step (ζ (N + m)) = (stageN ζ (N + m)).stepFace x y := by
          rw [hz]; rfl
        right
        refine ⟨y + q, ?_, ?_⟩
        · rw [hZ, hz]
          simp only [Step.vec, Prod.snd_add]
          push_cast
          omega
        · rw [hsucc, hstep, stepFace_UR, List.getElem?_append_right (by simp)]
          simpa using hq2

/-- An edge at depth `p` of `UR (stageN ζ N)` is activated as soon as `R` has dropped by `p + 1`. -/
theorem ur_activated (ζ : ℕ → Step) (N p e : ℕ) (hp : (stageN ζ N).UR[p]? = some e) (m : ℕ)
    (hm : (ZwalkN ζ (N + m)).2 - (ZwalkN ζ N).2 ≤ -((p : ℤ) + 1)) :
    ∃ k, lamId ζ k = e := by
  rcases ur_track ζ N p e hp m with ⟨k, -, -, hk⟩ | ⟨q, hq, -⟩
  · exact ⟨k, hk⟩
  · exfalso; have : (0 : ℤ) ≤ q := Int.natCast_nonneg q
    omega

end BipolarBusemann

end
