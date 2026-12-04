module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SeedMain
public import BipolarBusemann.Internal.Section4.RigidHdetStructFinal
public import BipolarBusemann.Internal.Section4.Lemma43WestMain

/-!
# `BallDet` set identifications, part 2: stage lemmas for the old block (packet BD-S)

Stage-level facts about `stageN ζ m` used to identify the old part of the sides of `P_{x_k}`, `k ≤ 0`:

* `ulOrFace`: every edge of a stage is on the upper-left list or on the boundary of a recorded face.
* `west_UL`: at a west time `τ_k`, `k ≤ 0`, the upper-left list of `M_{0,τ_k}` is the single active edge.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant

variable {ζ : ℕ → Step}

/-- Every edge of a stage is on the upper-left list or on the boundary of a face recorded before. -/
theorem ulOrFace (ζ : ℕ → Step) : ∀ (m e : ℕ), e < (stageN ζ m).E.length →
    e ∈ (stageN ζ m).UL ∨ ∃ t < m, ∃ x y, ζ t = Step.face x y ∧
      (e ∈ (newFace (stageN ζ t) x y).1 ∨ e ∈ (newFace (stageN ζ t) x y).2) := by
  intro m
  induction m with
  | zero =>
    intro e he
    left
    have : e = 0 := by simpa [stageN, KState.init] using he
    subst this
    simp [stageN, KState.init]
  | succ m ih =>
    intro e he
    rw [stageN_succ413] at he ⊢
    rcases hz : ζ m with _ | ⟨x, y⟩
    · have hstep : (stageN ζ m).step Step.east = (stageN ζ m).stepEast := rfl
      rw [hz] at he
      rw [hstep] at he ⊢
      cases hUR : (stageN ζ m).UR with
      | cons e0 UR' =>
        obtain ⟨hE, hUL, -⟩ := stepEast_cons_fields _ e0 UR' hUR
        rw [hE, List.length_set] at he
        rcases ih e he with h | ⟨t, ht, x', y', hzt, h⟩
        · left; rw [hUL]; exact List.mem_append_left _ h
        · right; exact ⟨t, by omega, x', y', hzt, h⟩
      | nil =>
        obtain ⟨hE, hUL, -⟩ := stepEast_nil_fields _ hUR
        rw [hE, List.length_append, List.length_singleton] at he
        by_cases hlt : e < (stageN ζ m).E.length
        · rcases ih e hlt with h | ⟨t, ht, x', y', hzt, h⟩
          · left; rw [hUL]; exact List.mem_append_left _ h
          · right; exact ⟨t, by omega, x', y', hzt, h⟩
        · left; rw [hUL]
          have : e = (stageN ζ m).E.length := by omega
          simp [this]
    · have hstep : (stageN ζ m).step (Step.face x y) = (stageN ζ m).stepFace x y := rfl
      rw [hz] at he
      rw [hstep] at he ⊢
      have hlen := face_len (stageN ζ m) x y
      by_cases hlt : e < (stageN ζ m).E.length
      · rcases ih e hlt with h | ⟨t, ht, x', y', hzt, h⟩
        · by_cases hj : e ∈ (stageN ζ m).UL.take (fj (stageN ζ m) x)
          · left; rw [stepFace_UL]; exact List.mem_append_left _ hj
          · right
            refine ⟨m, by omega, x, y, hz, Or.inl ?_⟩
            have : e ∈ (stageN ζ m).UL.drop (fj (stageN ζ m) x) := by
              rw [← List.take_append_drop (fj (stageN ζ m) x) (stageN ζ m).UL] at h
              exact (List.mem_append.mp h).resolve_left hj
            simp only [newFace, List.mem_append]
            exact Or.inr this
        · right; exact ⟨t, by omega, x', y', hzt, h⟩
      · right
        refine ⟨m, by omega, x, y, hz, ?_⟩
        rw [hlen] at he
        by_cases h1 : e < (stageN ζ m).E.length + fm (stageN ζ m) x
        · left
          simp only [newFace, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl ⟨e - (stageN ζ m).E.length, by omega, by omega⟩
        · right
          simp only [newFace, List.mem_cons, List.mem_map, List.mem_range]
          by_cases h2 : e = (stageN ζ m).E.length + fm (stageN ζ m) x
          · exact Or.inl h2
          · exact Or.inr ⟨e - ((stageN ζ m).E.length + fm (stageN ζ m) x + 1), by omega, by omega⟩

/-- At a west time `T_j` the upper-left list of the stage is the single active edge. -/
theorem west_UL (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (j : ℕ) :
    (stageN ζ (Tk ζ j)).UL = [lamId ζ (Tk ζ j)] := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Tk_zero]
    have hl : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
    rw [hl]
    simp [stageN, KState.init]
  · obtain ⟨n0, x, y, hTe, hz, hm, -⟩ := Tk_chunk hL hj
    rw [hTe, stageN_face hz, stepFace_UL, lamId_face hz]
    have hfj : fj (stageN ζ n0) x = 0 := by
      simp only [fj, faceJ]
      simp only [fm, faceM] at hm
      omega
    rw [hfj]
    simp

/-- **The old edges at a west time.**  Every edge of `M_{0,T_j}` is the active edge or lies on the boundary of
a face created before `T_j`. -/
theorem west_old_edge (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (j : ℕ) {e : ℕ}
    (he : e < (stageN ζ (Tk ζ j)).E.length) :
    e = lamId ζ (Tk ζ j) ∨ ∃ t < Tk ζ j, ∃ x y, ζ t = Step.face x y ∧
      (e ∈ (newFace (stageN ζ t) x y).1 ∨ e ∈ (newFace (stageN ζ t) x y).2) := by
  rcases ulOrFace ζ _ e he with h | h
  · left
    rw [west_UL hL j] at h
    simpa using h
  · right; exact h

/-- The edges on the boundary of a face recorded at step `t` have ids below the edge count after the step. -/
theorem face_edges_lt {t x y e : ℕ} (hz : ζ t = Step.face x y)
    (he : e ∈ (newFace (stageN ζ t) x y).1 ∨ e ∈ (newFace (stageN ζ t) x y).2) :
    e < (stageN ζ (t + 1)).E.length := by
  have hrl := newFace_mem hz
  have hlt := (KState.good_stageN ζ (t + 1)).inv.wf.face_lt hrl
  refine hlt e ?_
  rcases he with h | h
  · simp [h]
  · simp [h]

/-- One step: an edge of `UL` stays in `UL` or is consumed by the face step. -/
theorem ul_step (ζ : ℕ → Step) (m : ℕ) {e : ℕ} (he : e ∈ (stageN ζ m).UL) :
    e ∈ (stageN ζ (m + 1)).UL ∨ ∃ x y, ζ m = Step.face x y ∧ e ∈ (newFace (stageN ζ m) x y).1 := by
  rw [stageN_succ413]
  rcases hz : ζ m with _ | ⟨x, y⟩
  · left
    have hstep : (stageN ζ m).step Step.east = (stageN ζ m).stepEast := rfl
    rw [hstep]
    cases hUR : (stageN ζ m).UR with
    | cons e0 UR' =>
      rw [(stepEast_cons_fields _ e0 UR' hUR).2.1]; exact List.mem_append_left _ he
    | nil =>
      rw [(stepEast_nil_fields _ hUR).2.1]; exact List.mem_append_left _ he
  · have hstep : (stageN ζ m).step (Step.face x y) = (stageN ζ m).stepFace x y := rfl
    rw [hstep, stepFace_UL]
    by_cases hj : e ∈ (stageN ζ m).UL.take (fj (stageN ζ m) x)
    · left; exact List.mem_append_left _ hj
    · right
      refine ⟨x, y, rfl, ?_⟩
      have : e ∈ (stageN ζ m).UL.drop (fj (stageN ζ m) x) := by
        rw [← List.take_append_drop (fj (stageN ζ m) x) (stageN ζ m).UL] at he
        exact (List.mem_append.mp he).resolve_left hj
      simp only [newFace, List.mem_append]
      exact Or.inr this

/-- An edge of `UL` at time `t` is, at a later time `m`, still in `UL` or was consumed in between. -/
theorem ul_forward (ζ : ℕ → Step) {t e : ℕ} (he : e ∈ (stageN ζ t).UL) :
    ∀ m, t ≤ m → e ∈ (stageN ζ m).UL ∨ ∃ t', t ≤ t' ∧ t' < m ∧ ∃ x y, ζ t' = Step.face x y ∧
      e ∈ (newFace (stageN ζ t') x y).1 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => left; exact he
  | succ m hm ih =>
    rcases ih with h | ⟨t', h1, h2, hh⟩
    · rcases ul_step ζ m h with h' | ⟨x, y, hz, hmem⟩
      · left; exact h'
      · right; exact ⟨m, hm, by omega, x, y, hz, hmem⟩
    · right; exact ⟨t', h1, by omega, hh⟩

/-- The active edge of a face step is on `UL` right after the step and is the head of the right boundary. -/
theorem lam_mem_UL {t x y : ℕ} (hz : ζ t = Step.face x y) :
    lamId ζ (t + 1) ∈ (stageN ζ (t + 1)).UL ∧ lamId ζ (t + 1) ∈ (newFace (stageN ζ t) x y).2 := by
  refine ⟨?_, ?_⟩
  · rw [stageN_face hz, stepFace_UL, lamId_face hz]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · rw [lamId_face hz]
    simp [newFace]

/-- Old stubs: an old edge on `UL` at a later time was on `UL` or `UR` of the old stage; old stubs stay old. -/
theorem old_ul_or_ur (ζ : ℕ → Step) (n : ℕ) {e : ℕ} (he : e < (stageN ζ n).E.length) :
    ∀ m, n ≤ m → (e ∈ (stageN ζ m).UL → e ∈ (stageN ζ n).UL ∨ e ∈ (stageN ζ n).UR) ∧
      (e ∈ (stageN ζ m).UR → e ∈ (stageN ζ n).UR) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨fun h => Or.inl h, fun h => h⟩
  | succ m hm ih =>
    have hmono := stageN_E_mono ζ hm
    rw [stageN_succ413]
    rcases hz : ζ m with _ | ⟨x, y⟩
    · have hstep : (stageN ζ m).step Step.east = (stageN ζ m).stepEast := rfl
      rw [hstep]
      cases hUR : (stageN ζ m).UR with
      | cons e0 UR' =>
        obtain ⟨-, hUL, hUR', -⟩ := stepEast_cons_fields _ e0 UR' hUR
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [hUL] at h
          rcases List.mem_append.mp h with h | h
          · exact ih.1 h
          · have : e = e0 := by simpa using h
            subst this
            exact Or.inr (ih.2 (by rw [hUR]; exact List.mem_cons_self))
        · rw [hUR'] at h
          exact ih.2 (by rw [hUR]; exact List.mem_cons_of_mem _ h)
      | nil =>
        obtain ⟨-, hUL, hUR', -⟩ := stepEast_nil_fields _ hUR
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [hUL] at h
          rcases List.mem_append.mp h with h | h
          · exact ih.1 h
          · have : e = (stageN ζ m).E.length := by simpa using h
            omega
        · rw [hUR'] at h; simp at h
    · have hstep : (stageN ζ m).step (Step.face x y) = (stageN ζ m).stepFace x y := rfl
      rw [hstep]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [stepFace_UL] at h
        rcases List.mem_append.mp h with h | h
        · exact ih.1 (List.mem_of_mem_take h)
        · have : e = (stageN ζ m).E.length + fm (stageN ζ m) x := by simpa using h
          omega
      · rw [stepFace_UR] at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
          omega
        · exact ih.2 h

end BipolarBusemann.Internal.Section4

end
