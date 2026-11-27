module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR3

/-!
# Adjacent pairs in cyclic lists (packet K5c, part 4)

`Lin l a b` (consecutive entries `a, b` of the list) and `Wrap l a b` (last and first entries).  For a cycle
list of a permutation, the image of a member is its `Lin` or `Wrap` successor, and `Lin` splits over appends.
Used to check junction-regularity of a plan from the external lists.
-/

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

section lists

variable {X : Type*}

/-- `a, b` are consecutive entries of `l`. -/
def Lin (l : List X) (a b : X) : Prop := ∃ pre suf, l = pre ++ a :: b :: suf

/-- `a` is the last entry of `l`, `b` the first. -/
def Wrap (l : List X) (a b : X) : Prop := l.getLast? = some a ∧ l.head? = some b

theorem lin_append_left {A : List X} {a b : X} (B : List X) (h : Lin A a b) : Lin (A ++ B) a b := by
  obtain ⟨pre, suf, rfl⟩ := h
  exact ⟨pre, suf ++ B, by simp⟩

theorem lin_append_right {B : List X} {a b : X} (A : List X) (h : Lin B a b) : Lin (A ++ B) a b := by
  obtain ⟨pre, suf, rfl⟩ := h
  exact ⟨A ++ pre, suf, by simp⟩

theorem lin_append_cross {A B : List X} {a b : X} (ha : A.getLast? = some a) (hb : B.head? = some b) :
    Lin (A ++ B) a b := by
  obtain ⟨A', rfl⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨B', rfl⟩ := List.head?_eq_some_iff.mp hb
  exact ⟨A', B', by simp⟩

theorem lin_append {A B : List X} {a b : X} (h : Lin (A ++ B) a b) :
    Lin A a b ∨ Lin B a b ∨ (A.getLast? = some a ∧ B.head? = some b) := by
  obtain ⟨pre, suf, he⟩ := h
  rcases List.append_eq_append_iff.mp he with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · right; left; exact ⟨a', suf, h2⟩
  · rcases List.cons_eq_append_iff.mp h2 with ⟨h3, h4⟩ | ⟨c'', h3, h4⟩
    · right; left; exact ⟨[], suf, by rw [h4]; simp [h3]⟩
    · subst h3
      rcases List.cons_eq_append_iff.mp h4 with ⟨h5, h6⟩ | ⟨c''', h5, h6⟩
      · right; right
        subst h5
        refine ⟨by simp [h1], by simp [h6]⟩
      · left; subst h5; exact ⟨pre, c''', by simp [h1]⟩

theorem lin_of_cons_cons {a b : X} (pre suf : List X) : Lin (pre ++ a :: b :: suf) a b := ⟨pre, suf, rfl⟩

end lists

variable {D : Type u} [Fintype D] [DecidableEq D]

theorem IsCycleList.apply_of_lin {π : Equiv.Perm D} {l : List D} (h : IsCycleList π l) {a b : D}
    (hl : Lin l a b) : π a = b := by
  obtain ⟨pre, suf, he⟩ := hl
  exact CycChain.apply_of_cons (isCycleList_iff.mp h).2.2 he

theorem IsCycleList.apply_of_wrap {π : Equiv.Perm D} {l : List D} (h : IsCycleList π l) {a b : D}
    (hw : Wrap l a b) : π a = b := h.wrap hw.2 hw.1

theorem IsCycleList.lin_or_wrap {π : Equiv.Perm D} {l : List D} (h : IsCycleList π l) {e : D}
    (he : e ∈ l) : Lin l e (π e) ∨ Wrap l e (π e) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have h2 := h.2.2 i hi
  rw [h2]
  by_cases hlt : i + 1 < l.length
  · left
    have e : l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[i + 1] := by
      congr 1; exact Nat.mod_eq_of_lt hlt
    rw [e]
    refine ⟨l.take i, l.drop (i + 2), ?_⟩
    conv_lhs => rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons (by omega)]
  · right
    have hi' : i + 1 = l.length := by omega
    have e : l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[0]'(by omega) := by
      congr 1; rw [hi', Nat.mod_self]
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [List.getLast?_eq_getElem?, show l.length - 1 = i by omega, List.getElem?_eq_getElem hi]
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]

end QMap

end BipolarBusemann

end
