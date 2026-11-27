module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleR1

/-!
# Indexing the cycle of a recorded face (packet LL-T1)

A recorded face `rl` of type `(y+1, x+1)` has cycle `fwd ++ rev` of length `x + y + 2`: the first `x + 1`
darts are the even darts `2 rl.1[j]`, the last `y + 1` darts are odd.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem rl_fc_length (rl : List ℕ × List ℕ) :
    (faceCycle rl).length = rl.1.length + rl.2.length := by
  simp [faceCycle]

theorem rl_fc_fwd (rl : List ℕ × List ℕ) {j : ℕ} (hj : j < rl.1.length)
    (hj' : j < (faceCycle rl).length) : (faceCycle rl)[j] = 2 * rl.1[j] := by
  have heq : faceCycle rl = rl.1.map (2 * ·) ++ rl.2.reverse.map (2 * · + 1) := rfl
  rw [List.getElem_of_eq heq hj', List.getElem_append_left (by simpa using hj)]
  simp

theorem rl_fc_rev (rl : List ℕ × List ℕ) {j : ℕ} (hj : rl.1.length ≤ j)
    (hj' : j < (faceCycle rl).length) : (faceCycle rl)[j] % 2 = 1 := by
  have heq : faceCycle rl = rl.1.map (2 * ·) ++ rl.2.reverse.map (2 * · + 1) := rfl
  rw [List.getElem_of_eq heq hj', List.getElem_append_right (by simpa using hj)]
  simp [Nat.add_mod]

theorem rl_fc_last (rl : List ℕ × List ℕ) {r : ℕ} (h : rl.2.head? = some r)
    (hj : (faceCycle rl).length - 1 < (faceCycle rl).length) :
    (faceCycle rl)[(faceCycle rl).length - 1] = 2 * r + 1 := by
  obtain ⟨ms, hms⟩ : ∃ ms, rl.2 = r :: ms := by
    cases hh : rl.2 with
    | nil => simp [hh] at h
    | cons a l => rw [hh] at h; simp at h; exact ⟨l, by rw [h]⟩
  have : faceCycle rl = rl.1.map (2 * ·) ++ ms.reverse.map (2 * · + 1) ++ [2 * r + 1] := by
    unfold faceCycle; rw [hms]; simp
  have h2 : (faceCycle rl).getLast? = some (2 * r + 1) := by rw [this]; simp
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hj] at h2
  exact Option.some.inj h2

end KState

end BipolarBusemann

end
