module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Frozen.Infinite.evLim

/-!
# Quadrant map: persistence of edge records under the KMSW step

Edge records only change by the `missing` flag turning to `false`; the endpoints are persistent
(Lemma 2.7(3)).  Also: `evLim` of an eventually constant sequence.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem evLim_eq_some {α : Type*} {f : ℕ → Option α} {c : α}
    (h : ∀ᶠ k in Filter.atTop, f k = some c) : evLim f = some c := by
  have hex : ∃ c, ∀ᶠ k in Filter.atTop, f k = some c := ⟨c, h⟩
  unfold evLim
  simp only [hex, ↓reduceDIte]
  obtain ⟨k, hk1, hk2⟩ := (h.and hex.choose_spec).exists
  rw [hk1] at hk2
  exact congrArg some (Option.some.inj hk2).symm

theorem step_length_le (s : KState) (t : Step) : s.E.length ≤ (s.step t).E.length := by
  cases t with
  | east =>
    show s.E.length ≤ s.stepEast.E.length
    cases hUR : s.UR with
    | nil => rw [(KState.stepEast_nil_fields s hUR).1]; simp
    | cons e UR' => rw [(KState.stepEast_cons_fields s e UR' hUR).1]; simp
  | face x y =>
    show s.E.length ≤ (s.stepFace x y).E.length
    rw [KState.face_len]; omega

theorem stepEast_edge_old (s : KState) {f : ℕ} (hf : f < s.E.length) :
    (s.stepEast.edge f).tail = (s.edge f).tail ∧ (s.stepEast.edge f).head = (s.edge f).head ∧
      ((s.edge f).missing = false → (s.stepEast.edge f).missing = false) := by
  cases hUR : s.UR with
  | nil =>
    rw [KState.edge_def, (KState.stepEast_nil_fields s hUR).1, List.getElem?_append_left hf,
      ← KState.edge_def]
    exact ⟨rfl, rfl, id⟩
  | cons e UR' =>
    rw [KState.edge_of_E_eq s s.stepEast (KState.stepEast_cons_fields s e UR' hUR).1 f]
    by_cases h1 : e = f
    · subst h1
      simp [hf]
    · simp [h1]

/-- Endpoints of existing edges persist, and presence persists. -/
theorem step_edge_old (s : KState) (t : Step) {f : ℕ} (hf : f < s.E.length) :
    ((s.step t).edge f).tail = (s.edge f).tail ∧ ((s.step t).edge f).head = (s.edge f).head ∧
      ((s.edge f).missing = false → ((s.step t).edge f).missing = false) := by
  cases t with
  | east => exact stepEast_edge_old s hf
  | face x y =>
    have h := KState.face_old s x y hf
    change ((s.stepFace x y).edge f).tail = _ ∧ ((s.stepFace x y).edge f).head = _ ∧
      (_ → ((s.stepFace x y).edge f).missing = false)
    rw [h]
    exact ⟨rfl, rfl, id⟩

theorem stageN_edge_old (ζ : ℕ → Step) {n k : ℕ} (hnk : n ≤ k) {f : ℕ}
    (hf : f < (stageN ζ n).E.length) :
    f < (stageN ζ k).E.length ∧ ((stageN ζ k).edge f).tail = ((stageN ζ n).edge f).tail ∧
      ((stageN ζ k).edge f).head = ((stageN ζ n).edge f).head ∧
      (((stageN ζ n).edge f).missing = false → ((stageN ζ k).edge f).missing = false) := by
  induction k, hnk using Nat.le_induction with
  | base => exact ⟨hf, rfl, rfl, id⟩
  | succ k hnk ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨g1, g2, g3⟩ := step_edge_old (stageN ζ k) (ζ k) h1
    exact ⟨lt_of_lt_of_le h1 (step_length_le _ _), g1.trans h2, g2.trans h3, fun h => g3 (h4 h)⟩

end BipolarBusemann.Internal.Quadrant

end
