/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadCount
public import BipolarBusemann.Internal.Quadrant.Persist
public import BipolarBusemann.Internal.Infinite.EmbRun
public import BipolarBusemann.Frozen.Infinite.faceIdOfDart

/-!
# Shape of the recorded faces of a stage (packet G78c, deliverable 3, part 1)

Every recorded face `(r, l)` of a reachable state has `l = lam :: T` with `lam < b` for `b ∈ T`, a non-empty
right boundary `r`, all of whose entries are `< lam`, and `lam` is an edge of the state.  The face list
grows by appending, and a face step appends exactly one face.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The shape invariant of the recorded faces of a state. -/
def FacesShape (s : KState) : Prop :=
  ∀ rl ∈ s.faces, ∃ lam T, rl.2 = lam :: T ∧ (∀ b ∈ T, lam < b) ∧ rl.1 ≠ [] ∧
    (∀ a ∈ rl.1, a < lam) ∧ lam < s.E.length

theorem FacesShape.init : FacesShape KState.init := by
  intro rl h
  simp [KState.init] at h

theorem stepFace_E_length (s : KState) (x y : ℕ) :
    (s.stepFace x y).E.length = s.E.length + fm s x + 1 + y := by
  rw [stepFace_E]
  simp [faceNR, faceMR]
  omega

theorem fj_lt {s : KState} (hne : s.UL ≠ []) (x : ℕ) : fj s x < s.UL.length := by
  have := List.length_pos_iff.mpr hne
  unfold fj faceJ
  omega

theorem FacesShape.stepFace {s : KState} (hs : Good s) (h : FacesShape s) (x y : ℕ) :
    FacesShape (s.stepFace x y) := by
  intro rl hrl
  rw [stepFace_faces, List.mem_append] at hrl
  have hlen := stepFace_E_length s x y
  rcases hrl with hrl | hrl
  · obtain ⟨lam, T, h1, h2, h3, h4, h5⟩ := h rl hrl
    exact ⟨lam, T, h1, h2, h3, h4, by omega⟩
  · simp only [List.mem_singleton] at hrl
    subst hrl
    have hw := hs.inv.wf
    refine ⟨s.E.length + fm s x, (List.range y).map (fun i => s.E.length + fm s x + 1 + i), rfl, ?_, ?_, ?_, ?_⟩
    · intro b hb
      simp only [List.mem_map, List.mem_range] at hb
      obtain ⟨i, -, rfl⟩ := hb
      omega
    · have hj := fj_lt hw.ne x
      have : (s.UL.drop (fj s x)) ≠ [] := by
        intro hh
        have := congrArg List.length hh
        simp at this
        omega
      intro hh
      apply this
      have := List.append_eq_nil_iff.mp hh
      exact this.2
    · intro a ha
      simp only [List.mem_append, List.mem_map, List.mem_range] at ha
      rcases ha with ⟨i, hi, rfl⟩ | ha
      · omega
      · have := hw.lt a (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop ha))))
        omega
    · omega

theorem FacesShape.step {s : KState} (hs : Good s) (h : FacesShape s) (t : Step) :
    FacesShape (s.step t) := by
  cases t with
  | east =>
    change FacesShape s.stepEast
    intro rl hrl
    have hfa : s.stepEast.faces = s.faces := by
      cases hUR : s.UR with
      | nil => exact (stepEast_nil_fields s hUR).2.2.2.2.2.2
      | cons e UR' => exact (stepEast_cons_fields s e UR' hUR).2.2.2.2.2.2
    rw [hfa] at hrl
    obtain ⟨lam, T, h1, h2, h3, h4, h5⟩ := h rl hrl
    exact ⟨lam, T, h1, h2, h3, h4, lt_of_lt_of_le h5 (Internal.Quadrant.step_length_le s .east)⟩
  | face x y => exact FacesShape.stepFace hs h x y

theorem facesShape_stageN (ζ : ℕ → Step) (k : ℕ) : FacesShape (stageN ζ k) := by
  induction k with
  | zero => exact FacesShape.init
  | succ k ih => exact FacesShape.step (good_stageN ζ k) ih (ζ k)

end KState

end BipolarBusemann
