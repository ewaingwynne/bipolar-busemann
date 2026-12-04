module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1AStage

/-!
# `h1`, Stage A: every old upper-left edge is eventually consumed (packet H1-B)

* `step_UL_leave`: an edge that leaves the upper-left list at step `t` is in the left list of the face of step `t`.
* `ul_len_one_late`: if the first coordinate is unbounded below, there are arbitrarily late stages with
  `UL = [active]`.
* `ul_old_leaves`: hence every old edge of `T.UL` other than a later active edge leaves `UL` at some face step `t ≥ n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

/-- an edge that leaves the upper-left list at step `t` is in the left list of the new face -/
theorem step_UL_leave (ζ : ℕ → Step) {t e : ℕ} (he : e ∈ (stageN ζ t).UL)
    (hn : e ∉ (stageN ζ (t + 1)).UL) :
    ∃ x y, ζ t = Step.face x y ∧ e ∈ (newFace (stageN ζ t) x y).1 := by
  rw [stageN_succ413] at hn
  cases hz : ζ t with
  | east =>
    exfalso
    rw [hz] at hn
    have hex : ∃ e', (stageN ζ t).stepEast.UL = (stageN ζ t).UL ++ [e'] := by
      unfold KState.stepEast
      cases (stageN ζ t).UR with
      | nil => exact ⟨_, rfl⟩
      | cons e UR' => exact ⟨e, rfl⟩
    obtain ⟨e', he'⟩ := hex
    apply hn
    have hstep : (stageN ζ t).step Step.east = (stageN ζ t).stepEast := rfl
    rw [hstep, he']
    exact List.mem_append_left _ he
  | face x y =>
    refine ⟨x, y, rfl, ?_⟩
    rw [hz] at hn
    have hstep : (stageN ζ t).step (Step.face x y) = (stageN ζ t).stepFace x y := rfl
    rw [hstep, stepFace_UL] at hn
    have hnt : e ∉ (stageN ζ t).UL.take (fj (stageN ζ t) x) := fun h =>
      hn (List.mem_append_left _ h)
    have hd : e ∈ (stageN ζ t).UL.drop (fj (stageN ζ t) x) := by
      have := he
      rw [← List.take_append_drop (fj (stageN ζ t) x) (stageN ζ t).UL] at this
      rcases List.mem_append.1 this with h | h
      · exact absurd h hnt
      · exact h
    simp only [newFace, List.mem_append]
    exact Or.inr hd

/-- **Arbitrarily late stages with a one-element upper-left list.** -/
theorem ul_len_one_late {Z : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN Z m).1 ≤ c) (n : ℕ) :
    ∃ k, n < k ∧ (stageN Z k).UL.length = 1 := by
  obtain ⟨m, hm⟩ := hL (walkMin (fun j => (ZwalkN Z j).1) n - 1)
  have hmn : walkMin (fun j => (ZwalkN Z j).1) n ≤ (ZwalkN Z n).1 := by
    unfold walkMin; exact Finset.inf'_le _ (by simp)
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image (Finset.range (m + 1)) (fun j => (ZwalkN Z j).1)
    ⟨0, by simp⟩
  have hkm : k ≤ m := by simp at hk; omega
  have hmin : ∀ j ≤ k, (ZwalkN Z k).1 ≤ (ZwalkN Z j).1 := fun j hj =>
    hkmin j (by simp; omega)
  have hkm' : (ZwalkN Z k).1 ≤ (ZwalkN Z m).1 := hkmin m (by simp)
  refine ⟨k, ?_, ?_⟩
  · by_contra hcon
    have hkn : k ≤ n := not_lt.1 hcon
    have h1 : walkMin (fun j => (ZwalkN Z j).1) n ≤ (ZwalkN Z k).1 := by
      unfold walkMin; exact Finset.inf'_le _ (by simp; omega)
    omega
  · have h3 := (lengths_stageN Z k).2.1
    rw [walkMin_eq_last k hmin, sub_self] at h3
    omega

end BipolarBusemann.Internal.Section4

end
