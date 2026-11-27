module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.TDStage
public import BipolarBusemann.Frozen.Infinite.faceSidePlane
public import BipolarBusemann.Frozen.Infinite.faceLeftOf
public import BipolarBusemann.Frozen.Infinite.faceRightOf

/-!
# Lemma 2.13, submap: the time dictionary (packet IN5, deliverable TD)

If the face on the left (right) of the edge `λ_t` exists, it is a face step `j` with `t < j` (`j ≤ t`).
-/

@[expose] public section

namespace BipolarBusemann

open Filter

/-- The inner term of the double limit `faceSidePlane`: the time of the face containing the dart `d`,
seen in the stage `m_{a,a+k}`. -/
def faceT (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (d : ℕ) : Option ℤ :=
  (faceIdOfDart (stage ξ a k) d).bind fun e => (edgeTime (shiftSeq ξ a) k e).map fun i => a + (i : ℤ)

/-- The dart of the edge `λ_t` (forward for `σ = false`, backward for `σ = true`), in the stage from `a`. -/
def sideDart (ξ : ℤ → Step) (a t : ℤ) (σ : Bool) : ℕ :=
  2 * lamId (shiftSeq ξ a) (t - a).toNat + if σ then 1 else 0

theorem faceSidePlane_eq (ξ : ℤ → Step) (t : ℤ) (σ : Bool) :
    faceSidePlane ξ t σ = evLimBot fun a => if a ≤ t then
      evLim (fun k => faceT ξ a k (sideDart ξ a t σ)) else none := rfl

theorem faceT_eq (ξ : ℤ → Step) (a : ℤ) (k d : ℕ) :
    faceT ξ a k d = (faceIdx (shiftSeq ξ a) k d).map fun i => a + (i : ℤ) := by
  unfold faceT faceIdx
  show ((faceIdOfDart (stageN (shiftSeq ξ a) k) d).bind _) = _
  cases faceIdOfDart (stageN (shiftSeq ξ a) k) d with
  | none => rfl
  | some f =>
    cases edgeTime (shiftSeq ξ a) k f <;> rfl

theorem eventually_of_evLimBot_eq_some {α : Type*} {g : ℤ → Option α} {c : α}
    (h : evLimBot g = some c) : ∀ᶠ a in atBot, g a = some c := by
  classical
  by_cases hc : ∃ x, ∀ᶠ a in atBot, g a = some x
  · have h1 : evLimBot g = some hc.choose := by simp only [evLimBot, dif_pos hc]
    rw [h1] at h
    have := hc.choose_spec
    rwa [Option.some.inj h] at this
  · simp only [evLimBot, dif_neg hc] at h
    exact absurd h (by simp)

/-- A value of `faceSidePlane` is eventually the value in the stages. -/
theorem faceSide_eventually {ξ : ℤ → Step} {t : ℤ} {σ : Bool} {j : ℤ}
    (h : faceSidePlane ξ t σ = some j) :
    ∀ᶠ a in atBot, a ≤ t ∧ ∀ᶠ k in atTop, faceT ξ a k (sideDart ξ a t σ) = some j := by
  rw [faceSidePlane_eq] at h
  filter_upwards [eventually_of_evLimBot_eq_some h] with a ha
  by_cases hat : a ≤ t
  · rw [if_pos hat] at ha
    exact ⟨hat, eventually_of_evLim_eq_some ha⟩
  · rw [if_neg hat] at ha; simp at ha

theorem step_shift (ξ : ℤ → Step) (a : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    shiftSeq ξ a (j - 1) = ξ (a + (j : ℤ)) := by
  unfold shiftSeq
  congr 1
  omega

theorem faceSide_stage {ξ : ℤ → Step} {t j : ℤ} {σ : Bool} (h : faceSidePlane ξ t σ = some j) :
    ∃ a ≤ t, ∃ k i j' : ℕ, (t - a).toNat = i ∧ a + (i : ℤ) = t ∧ a + (j' : ℤ) = j ∧
      faceIdx (shiftSeq ξ a) k (2 * lamId (shiftSeq ξ a) i + if σ then 1 else 0) = some j' := by
  obtain ⟨a, ⟨hat, hk⟩⟩ := (faceSide_eventually h).exists
  obtain ⟨k, hk⟩ := hk.exists
  rw [faceT_eq] at hk
  cases hfi : faceIdx (shiftSeq ξ a) k (sideDart ξ a t σ) with
  | none => rw [hfi] at hk; simp at hk
  | some j' =>
    rw [hfi] at hk
    have hjj : a + (j' : ℤ) = j := Option.some.inj hk
    exact ⟨a, hat, k, (t - a).toNat, j', rfl, by omega, hjj, hfi⟩

/-- TD, left side: the face on the left of `λ_t` is a face step after `t`. -/
theorem faceLeftOf_gt {ξ : ℤ → Step} {t j : ℤ} (h : faceLeftOf ξ t = some j) :
    t < j ∧ ξ j ≠ Step.east := by
  obtain ⟨a, hat, k, i, j', hi, hti, hj, hf⟩ := faceSide_stage (σ := false) h
  simp only [Bool.false_eq_true, if_false, add_zero] at hf
  obtain ⟨h1, h2, x, y, hxy⟩ := faceIdx_left hf
  refine ⟨by omega, ?_⟩
  have := step_shift ξ a h2
  rw [hxy] at this
  rw [← hj, ← this]
  intro h; cases h

/-- TD, right side: the face on the right of `λ_t` is a face step at or before `t`. -/
theorem faceRightOf_le {ξ : ℤ → Step} {t j : ℤ} (h : faceRightOf ξ t = some j) :
    j ≤ t ∧ ξ j ≠ Step.east := by
  obtain ⟨a, hat, k, i, j', hi, hti, hj, hf⟩ := faceSide_stage (σ := true) h
  simp only [if_true] at hf
  obtain ⟨h1, h2, x, y, hxy⟩ := faceIdx_right hf
  refine ⟨by omega, ?_⟩
  have := step_shift ξ a h2
  rw [hxy] at this
  rw [← hj, ← this]
  intro h; cases h

/-- The time dictionary: `jR ≤ t < jL`, both face steps. -/
theorem time_dictionary {ξ : ℤ → Step} {t jL jR : ℤ} (hL : faceLeftOf ξ t = some jL)
    (hR : faceRightOf ξ t = some jR) :
    jR ≤ t ∧ t < jL ∧ ξ jL ≠ Step.east ∧ ξ jR ≠ Step.east :=
  ⟨(faceRightOf_le hR).1, (faceLeftOf_gt hL).1, (faceLeftOf_gt hL).2, (faceRightOf_le hR).2⟩

end BipolarBusemann

end
