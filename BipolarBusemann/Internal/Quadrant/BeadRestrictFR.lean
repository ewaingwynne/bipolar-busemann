/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState_rotIter_opt
public import BipolarBusemann.Frozen.KMSW.KState_leftNb
public import BipolarBusemann.Frozen.KMSW.KState

/-!
# First returns of the rotation of a state (packet G78b, deliverable 3, part 1)

`FirstRet s n d y` says that `y` is the first return to the darts `< n` of the rotation orbit of `d` in
the map of `s`.  `FirstRet.trans` composes first returns across a step: if each step `s → s'` restricts to
`s` on the darts `< n'`, then a first return to the darts `< n ≤ n'` of `s` is one of `s'`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- `y` is the first return to the darts `< n` of the rotation orbit of `d`. -/
def FirstRet (s : KState) (n d y : ℕ) : Prop :=
  ∃ m, 0 < m ∧ s.rotIter? m d = some y ∧
    ∀ j, 0 < j → j < m → ∀ z, s.rotIter? j d = some z → ¬ z < n

theorem rotIter_add (s : KState) (a b d : ℕ) :
    s.rotIter? (a + b) d = (s.rotIter? a d).bind (fun x => s.rotIter? b x) := by
  induction b with
  | zero => cases h : s.rotIter? a d <;> simp [rotIter?, h]
  | succ b ih =>
    show (s.rotIter? (a + b) d).bind s.leftNb = _
    rw [ih]
    cases h : s.rotIter? a d <;> simp [rotIter?]

theorem FirstRet.one {s : KState} {n d y : ℕ} (h : s.leftNb d = some y) : s.FirstRet n d y :=
  ⟨1, Nat.one_pos, by simp [rotIter?, h], fun j hj hj1 => by omega⟩

theorem rotIter_some_of_le {s : KState} {a b d y : ℕ} (hab : a ≤ b) (h : s.rotIter? b d = some y) :
    ∃ w, s.rotIter? a d = some w := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [rotIter_add] at h
  cases h' : s.rotIter? a d with
  | none => rw [h'] at h; simp at h
  | some w => exact ⟨w, rfl⟩

/-- Composition of first returns across a step. -/
theorem FirstRet.trans {s s' : KState} {n n' : ℕ} (hnn : n ≤ n')
    (hstep : ∀ x, x < n' → ∀ z, s.leftNb x = some z → z < n' ∧ s'.FirstRet n' x z)
    {d y : ℕ} (hd : d < n') (h : s.FirstRet n d y) : s'.FirstRet n d y := by
  obtain ⟨M, hM, hMy, hMin⟩ := h
  have key : ∀ j, j ≤ M → ∃ τ, (j = 0 → τ = 0) ∧ (0 < j → 0 < τ) ∧
      s'.rotIter? τ d = s.rotIter? j d ∧ (∀ w, s.rotIter? j d = some w → w < n') ∧
      ∀ i, 0 < i → i < τ → ∀ z, s'.rotIter? i d = some z →
        (n' ≤ z ∨ ∃ i', 0 < i' ∧ i' < j ∧ s.rotIter? i' d = some z) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, fun _ => rfl, fun h => absurd h (by omega), rfl, ?_, fun i hi hi' => by omega⟩
      intro w hw
      simp [rotIter?] at hw
      omega
    | succ j ih =>
      intro hj
      obtain ⟨τ, h0, hpos, hτ, hlt, hmid⟩ := ih (by omega)
      obtain ⟨w, hw⟩ := rotIter_some_of_le (a := j) (by omega) hMy
      obtain ⟨w', hw'⟩ := rotIter_some_of_le (a := j + 1) hj hMy
      have hnext : s.leftNb w = some w' := by
        have : s.rotIter? (j + 1) d = (s.rotIter? j d).bind s.leftNb := rfl
        rw [hw] at this
        simpa [hw'] using this.symm
      obtain ⟨hw'lt, m', hm', hrot', hmin'⟩ := hstep w (hlt w hw) w' hnext
      refine ⟨τ + m', fun h => by omega, fun _ => by omega, ?_, ?_, ?_⟩
      · rw [rotIter_add, hτ, hw]
        simpa [hw'] using hrot'
      · intro v hv
        rw [hw'] at hv
        have := Option.some.inj hv
        subst this
        exact hw'lt
      · intro i hi hi' z hz
        by_cases hit : i < τ
        · rcases hmid i hi hit z hz with h1 | ⟨i', h1, h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨i', h1, by omega, h3⟩
        · by_cases hiτ : i = τ
          · subst hiτ
            rw [hτ, hw] at hz
            have := Option.some.inj hz
            subst this
            exact Or.inr ⟨j, by omega, by omega, hw⟩
          · obtain ⟨i'', rfl⟩ := Nat.exists_eq_add_of_le (show τ ≤ i by omega)
            rw [rotIter_add, hτ, hw] at hz
            simp only [Option.bind_some] at hz
            have hi''pos : 0 < i'' := by omega
            have := hmin' i'' hi''pos (by omega) z hz
            exact Or.inl (by omega)
  obtain ⟨τ, h0, hpos, hτ, hlt, hmid⟩ := key M le_rfl
  refine ⟨τ, hpos hM, by rw [hτ]; exact hMy, ?_⟩
  intro i hi hi' z hz
  rcases hmid i hi hi' z hz with h1 | ⟨i', h1, h2, h3⟩
  · omega
  · exact hMin i' h1 h2 z h3

end KState

end BipolarBusemann
