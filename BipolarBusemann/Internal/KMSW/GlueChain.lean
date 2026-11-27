module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QMap
public import BipolarBusemann.Internal.KMSW.GlueCyc

/-!
# Chain form of a cycle list, and cycles from `List.formPerm` (packet K4b)

`CycChain π l`: the permutation `π` sends each entry of `l` to the next one, and the last to the first.
For a nodup list this is `IsCycleList π l` (`isCycleList_iff`).  `formPerm_cycChain`: the permutation
`List.formPerm ℓ` of a nodup list is a cycle along `ℓ`.
-/

@[expose] public section

namespace BipolarBusemann

namespace QMap

/-- `π` moves along the list `l` (consecutive entries) and closes it up (last to first). -/
def CycChain {X : Type*} (π : Equiv.Perm X) (l : List X) : Prop :=
  l.IsChain (fun a b => π a = b) ∧ ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, π a = b

variable {X : Type*}

theorem isCycleList_iff {φ : Equiv.Perm X} {l : List X} :
    IsCycleList φ l ↔ l ≠ [] ∧ l.Nodup ∧ CycChain φ l := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [h3 i (by omega)]
      simp only [Nat.mod_eq_of_lt hi]
    · intro a ha b hb
      have hpos : 0 < l.length := List.length_pos_iff.mpr h1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hb
      simp only [Option.mem_def, Option.some.injEq] at ha hb
      subst ha; subst hb
      have := h3 (l.length - 1) (by omega)
      rw [this]
      simp only [show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    rw [List.isChain_iff_getElem] at h3
    by_cases hlt : i + 1 < l.length
    · simp only [Nat.mod_eq_of_lt hlt]; exact h3 i hlt
    · have hi' : i + 1 = l.length := by omega
      simp only [hi', Nat.mod_self]
      apply h4
      · rw [List.getLast?_eq_getElem?, show l.length - 1 = i by omega, List.getElem?_eq_getElem hi]
        rfl
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl

/-- Reading a `CycChain` by position. -/
theorem CycChain.getElem {π : Equiv.Perm X} {l : List X} (h : CycChain π l) (i : ℕ)
    (hi : i < l.length) : π l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨h3, h4⟩ := h
  rw [List.isChain_iff_getElem] at h3
  by_cases hlt : i + 1 < l.length
  · simp only [Nat.mod_eq_of_lt hlt]; exact h3 i hlt
  · have hi' : i + 1 = l.length := by omega
    simp only [hi', Nat.mod_self]
    apply h4
    · rw [List.getLast?_eq_getElem?, show l.length - 1 = i by omega, List.getElem?_eq_getElem hi]
      rfl
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl

/-- A `CycChain` from the positional description. -/
theorem cycChain_of_getElem {π : Equiv.Perm X} {l : List X}
    (h : ∀ i (hi : i < l.length), π l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) :
    CycChain π l := by
  refine ⟨?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [h i (by omega)]
    simp only [Nat.mod_eq_of_lt hi]
  · intro a ha b hb
    have hpos : 0 < l.length := by
      rcases l with _ | ⟨x, l⟩
      · simp at ha
      · simp
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hb
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    subst ha; subst hb
    rw [h (l.length - 1) (by omega)]
    simp only [show l.length - 1 + 1 = l.length by omega, Nat.mod_self]

variable [DecidableEq X]

/-- The cycle `List.formPerm ℓ` of a nodup list moves along `ℓ` and closes it up. -/
theorem formPerm_cycChain {ℓ : List X} (hnd : ℓ.Nodup) (h2 : 2 ≤ ℓ.length) :
    CycChain (List.formPerm ℓ) ℓ := by
  refine ⟨?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.formPerm_apply_getElem ℓ hnd i (by omega)]
    simp only [Nat.mod_eq_of_lt hi]
  · intro a ha b hb
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    subst ha; subst hb
    rw [List.formPerm_apply_getElem ℓ hnd (ℓ.length - 1) (by omega)]
    simp only [show ℓ.length - 1 + 1 = ℓ.length by omega, Nat.mod_self]

end QMap

end BipolarBusemann

end
