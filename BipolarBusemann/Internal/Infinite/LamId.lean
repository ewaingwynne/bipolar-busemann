module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.StepLoc

/-!
# Active edges (packet LL-B1)

The active edge `λ_k` of the stage `stageN ζ k` is a new edge id or a previously missing edge, never an
earlier active edge (`lamId` is injective), and every present edge of a stage is some `λ_i`, `i ≤ k`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem active_stepEast_cons {s : KState} {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') :
    s.stepEast.active = e := by
  have := (stepEast_cons_fields s e UR' hUR).2.1
  unfold active; rw [this]; simp

theorem active_stepEast_nil {s : KState} (hUR : s.UR = []) : s.stepEast.active = s.E.length := by
  have := (stepEast_nil_fields s hUR).2.1
  unfold active; rw [this]; simp

theorem active_stepFace (s : KState) (x y : ℕ) : (s.stepFace x y).active = s.E.length + fm s x := by
  have := stepFace_UL s x y
  unfold active; rw [this]; simp

theorem step_active_cases {s : KState} (hs : Inv s) (t : Step) :
    s.E.length ≤ (s.step t).active ∨
      ((s.step t).active < s.E.length ∧ (s.edge (s.step t).active).missing = true) := by
  cases t with
  | east =>
    show s.E.length ≤ s.stepEast.active ∨ _
    cases hUR : s.UR with
    | nil => left; rw [active_stepEast_nil hUR]
    | cons e UR' =>
      right
      have h0 : (s.step Step.east).active = e := active_stepEast_cons hUR
      rw [h0]
      exact ⟨hs.wf.lt e (by simp [hUR]), hs.wf.ur e (by simp [hUR])⟩
  | face x y =>
    left
    show s.E.length ≤ (s.stepFace x y).active
    rw [active_stepFace]; omega

theorem step_new_present_active {s : KState} (hs : Inv s) (t : Step) {e : ℕ}
    (he : s.E.length ≤ e) (he' : e < (s.step t).E.length)
    (hm : ((s.step t).edge e).missing = false) : e = (s.step t).active := by
  cases t with
  | east =>
    show e = s.stepEast.active
    cases hUR : s.UR with
    | nil =>
      rw [active_stepEast_nil hUR]
      have : s.stepEast.E.length = s.E.length + 1 := by
        rw [(stepEast_nil_fields s hUR).1]; simp
      have h2 : s.stepEast.E.length = s.E.length + 1 := this
      have : (s.step Step.east).E.length = s.stepEast.E.length := rfl
      omega
    | cons f UR' =>
      have := (stepEast_cons_edge hs.wf hUR).2.2.1
      have h3 : (s.step Step.east).E.length = s.stepEast.E.length := rfl
      omega
  | face x y =>
    show e = (s.stepFace x y).active
    rw [active_stepFace]
    have hl : (s.step (Step.face x y)).E.length = s.E.length + fm s x + 1 + y := face_len s x y
    by_cases h1 : e < s.E.length + fm s x
    · exfalso
      obtain ⟨i, rfl⟩ : ∃ i, e = s.E.length + i := ⟨e - s.E.length, by omega⟩
      have := face_nR s x y (i := i) (by omega)
      have h4 : ((s.step (Step.face x y)).edge (s.E.length + i)).missing = true := by
        show ((s.stepFace x y).edge _).missing = true
        rw [this]
      rw [h4] at hm; simp at hm
    · by_cases h2 : e = s.E.length + fm s x
      · exact h2
      · exfalso
        obtain ⟨i, rfl⟩ : ∃ i, e = s.E.length + fm s x + 1 + i := ⟨e - (s.E.length + fm s x + 1), by omega⟩
        have := face_mR s x y (i := i) (by omega)
        have h4 : ((s.step (Step.face x y)).edge (s.E.length + fm s x + 1 + i)).missing = true := by
          show ((s.stepFace x y).edge _).missing = true
          rw [this]
        rw [h4] at hm; simp at hm

theorem lamId_succ (ζ : ℕ → Step) (n : ℕ) : lamId ζ (n + 1) = ((stageN ζ n).step (ζ n)).active := rfl

theorem lamId_present (ζ : ℕ → Step) (i : ℕ) : ((stageN ζ i).edge (lamId ζ i)).missing = false :=
  (good_stageN ζ i).inv.wf.ul _ (good_stageN ζ i).inv.wf.active_mem

theorem lamId_ne_of_lt (ζ : ℕ → Step) {i i' : ℕ} (h : i < i') : lamId ζ i ≠ lamId ζ i' := by
  obtain ⟨n, rfl⟩ : ∃ n, i' = n + 1 := ⟨i' - 1, by omega⟩
  have hin : i ≤ n := by omega
  rw [lamId_succ]
  intro heq
  rcases step_active_cases (good_stageN ζ n).inv (ζ n) with h1 | ⟨h1, h2⟩
  · have := lt_of_lt_of_le (lamId_lt ζ i) (stageN_E_mono ζ hin)
    omega
  · have hp := stageN_present ζ hin (lamId_lt ζ i) (lamId_present ζ i)
    rw [← heq] at h2
    rw [h2] at hp; simp at hp

theorem lamId_inj (ζ : ℕ → Step) {i i' : ℕ} (h : lamId ζ i = lamId ζ i') : i = i' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact lamId_ne_of_lt ζ h1 h
  · exact lamId_ne_of_lt ζ h1 h.symm

theorem present_is_lam (ζ : ℕ → Step) (n : ℕ) :
    ∀ e, e < (stageN ζ n).E.length → ((stageN ζ n).edge e).missing = false →
      ∃ i ≤ n, lamId ζ i = e := by
  induction n with
  | zero =>
    intro e he _
    have : e = 0 := by simpa [stageN, KState.init] using he
    exact ⟨0, le_rfl, by simp [this, lamId, stageN, KState.init, active]⟩
  | succ n ih =>
    intro e he hm
    have hs := (good_stageN ζ n).inv
    have he2 : e < ((stageN ζ n).step (ζ n)).E.length := he
    have hm2 : (((stageN ζ n).step (ζ n)).edge e).missing = false := hm
    by_cases hlt : e < (stageN ζ n).E.length
    · by_cases hmo : ((stageN ζ n).edge e).missing = false
      · obtain ⟨i, hi, rfl⟩ := ih e hlt hmo
        exact ⟨i, by omega, rfl⟩
      · have hne : (((stageN ζ n).step (ζ n)).edge e).missing ≠ ((stageN ζ n).edge e).missing := by
          rw [hm2]; simpa using hmo
        obtain ⟨hteast, hh⟩ := step_missing_old hs (ζ n) hlt hne
        -- the changed edge is the head of the upper-right boundary, which becomes active
        have hstep : (stageN ζ n).step (ζ n) = (stageN ζ n).stepEast := by rw [hteast]; rfl
        cases hUR : (stageN ζ n).UR with
        | nil => rw [hUR] at hh; simp at hh
        | cons f UR' =>
          rw [hUR] at hh
          simp at hh
          subst hh
          exact ⟨n + 1, le_rfl, by rw [lamId_succ, hstep]; exact active_stepEast_cons hUR⟩
    · exact ⟨n + 1, le_rfl, by
        rw [lamId_succ]; exact (step_new_present_active hs (ζ n) (by omega) he2 hm2).symm⟩

end KState

end BipolarBusemann

end
