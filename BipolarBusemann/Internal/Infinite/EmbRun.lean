module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.EmbFace
public import BipolarBusemann.Internal.KMSW.Reach
public import BipolarBusemann.Internal.KMSW.Stage
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.shiftSeq

/-!
# Stage embedding across starts: the embedding of whole runs (packet LL-B1)

`Emb.step` combines the east and face steps.  `Emb.run` runs the same steps from the initial state and
from an arbitrary reachable state `T`: the stage of start `a` embeds into the stage of start `a' ≤ a`,
sending the active edge `λ_t` to the active edge `λ_t` of the earlier start.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem Emb.step {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : Emb s S π ψ)
    (t : Step) :
    ∃ π' ψ', Emb (s.step t) (S.step t) π' ψ' ∧ (∀ e < s.E.length, π' e = π e) := by
  cases t with
  | east => exact Emb.stepEast hs hS h
  | face x y => exact Emb.stepFace hs hS h x y

theorem step_E_length_le (s : KState) (hs : Inv s) (t : Step) :
    s.E.length ≤ (s.step t).E.length := by
  cases t with
  | east =>
    show s.E.length ≤ s.stepEast.E.length
    cases hUR : s.UR with
    | nil => rw [(stepEast_nil_fields s hUR).1]; simp
    | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).1]; simp
  | face x y => show s.E.length ≤ (s.stepFace x y).E.length; rw [face_len]; omega

/-- Edge records keep their endpoints along a step. -/
theorem step_edge_ends (s : KState) (hs : Inv s) (t : Step) {e : ℕ} (he : e < s.E.length) :
    ((s.step t).edge e).tail = (s.edge e).tail ∧ ((s.step t).edge e).head = (s.edge e).head := by
  cases t with
  | east =>
    show (s.stepEast.edge e).tail = _ ∧ (s.stepEast.edge e).head = _
    cases hUR : s.UR with
    | nil =>
      rw [edge_of_E_append s s.stepEast _ (stepEast_nil_fields s hUR).1 he]; exact ⟨rfl, rfl⟩
    | cons f UR' => exact (stepEast_cons_edge hs.wf hUR).1 e
  | face x y =>
    show ((s.stepFace x y).edge e).tail = _ ∧ ((s.stepFace x y).edge e).head = _
    rw [face_old s x y he]; exact ⟨rfl, rfl⟩

/-- Present edges stay present along a step. -/
theorem step_present (s : KState) (hs : Inv s) (t : Step) {e : ℕ} (he : e < s.E.length)
    (hm : (s.edge e).missing = false) : ((s.step t).edge e).missing = false := by
  by_contra hne
  have hne' : ((s.step t).edge e).missing ≠ (s.edge e).missing := by
    rw [hm]; simpa using hne
  obtain ⟨rfl, hh⟩ := step_missing_old hs t he hne'
  cases hUR : s.UR with
  | nil => rw [hUR] at hh; simp at hh
  | cons f UR' =>
    rw [hUR] at hh
    simp at hh
    subst hh
    have := (stepEast_cons_edge hs.wf hUR).2.2.2
    exact hne (by exact this)

theorem good_stageN (ζ : ℕ → Step) (n : ℕ) : Good (stageN ζ n) := by
  rw [stageN_eq_runSteps]; exact good_runSteps _

theorem stageN_succ (ζ : ℕ → Step) (n : ℕ) : stageN ζ (n + 1) = (stageN ζ n).step (ζ n) := rfl

theorem lamId_lt (ζ : ℕ → Step) (n : ℕ) : lamId ζ n < (stageN ζ n).E.length :=
  (good_stageN ζ n).inv.wf.lt (stageN ζ n).active
    (by simp [(good_stageN ζ n).inv.wf.active_mem])

theorem stageN_E_mono (ζ : ℕ → Step) {a b : ℕ} (h : a ≤ b) :
    (stageN ζ a).E.length ≤ (stageN ζ b).E.length := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (step_E_length_le _ (good_stageN ζ b).inv _)

theorem stageN_edge_ends (ζ : ℕ → Step) {a b : ℕ} (h : a ≤ b) {e : ℕ}
    (he : e < (stageN ζ a).E.length) :
    ((stageN ζ b).edge e).tail = ((stageN ζ a).edge e).tail ∧
      ((stageN ζ b).edge e).head = ((stageN ζ a).edge e).head := by
  induction b, h using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ b hb ih =>
    have := step_edge_ends (stageN ζ b) (good_stageN ζ b).inv (ζ b) (lt_of_lt_of_le he (stageN_E_mono ζ hb))
    exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩

theorem stageN_present (ζ : ℕ → Step) {a b : ℕ} (h : a ≤ b) {e : ℕ}
    (he : e < (stageN ζ a).E.length) (hm : ((stageN ζ a).edge e).missing = false) :
    ((stageN ζ b).edge e).missing = false := by
  induction b, h using Nat.le_induction with
  | base => exact hm
  | succ b hb ih =>
    exact step_present (stageN ζ b) (good_stageN ζ b).inv (ζ b)
      (lt_of_lt_of_le he (stageN_E_mono ζ hb)) ih

/-- The embedding of whole runs: the same steps applied to the initial state and to `stageN ζ' δ`. -/
theorem Emb.run {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) :
    ∀ n, ∃ π ψ, Emb (stageN ζ n) (stageN ζ' (δ + n)) π ψ ∧
      ∀ t ≤ n, π (lamId ζ t) = lamId ζ' (δ + t) := by
  intro n
  induction n with
  | zero =>
    refine ⟨_, _, Emb.init (good_stageN ζ' δ), fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    simp [lamId, stageN, KState.init, active]
  | succ n ih =>
    obtain ⟨π, ψ, hE, hlam⟩ := ih
    have hs := good_stageN ζ n
    have hS := good_stageN ζ' (δ + n)
    obtain ⟨π', ψ', hE', hold⟩ := Emb.step hs hS hE (ζ n)
    refine ⟨π', ψ', ?_, fun t ht => ?_⟩
    · have : stageN ζ' (δ + (n + 1)) = (stageN ζ' (δ + n)).step (ζ n) := by
        rw [← hζ n]; rfl
      rw [this]; exact hE'
    · by_cases htn : t ≤ n
      · have hlt : lamId ζ t < (stageN ζ n).E.length :=
          lt_of_lt_of_le (lamId_lt ζ t) (stageN_E_mono ζ htn)
        rw [hold _ hlt, hlam t htn]
      · obtain rfl : t = n + 1 := by omega
        have hw' := (good_stageN ζ (n + 1)).inv.wf
        have := hE'.active_eq hw'
        have e1 : stageN ζ' (δ + (n + 1)) = (stageN ζ' (δ + n)).step (ζ n) := by
          rw [← hζ n]; rfl
        show π' (stageN ζ (n + 1)).active = (stageN ζ' (δ + (n + 1))).active
        rw [e1]
        exact this.symm

end KState

end BipolarBusemann

end
