module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelDef
public import BipolarBusemann.Internal.KMSW.GlueIsQ

/-!
# Generic cycle facts for `peel_glue` (packet K5a)

Reading `faceTail` off a cycle list, `CycChain` consequences, list helpers for `takeWhile` / `dropWhile`,
and the shape of the new darts `newF`, `newB` of `glue`.
-/

@[expose] public section

namespace BipolarBusemann

namespace QMap

section generic

variable {X : Type*}

theorem CycChain.apply_of_cons {π : Equiv.Perm X} {l A B : List X} {x z : X} (h : CycChain π l)
    (hl : l = A ++ x :: z :: B) : π x = z := by
  have := h.1.infix (l₁ := [x, z]) ⟨A, B, by simp [hl]⟩
  simpa using this

theorem CycChain.apply_of_split {π : Equiv.Perm X} {l A R : List X} {x : X} (h : CycChain π l)
    (hl : l = A ++ x :: R) (hR : R ≠ []) : ∃ z ∈ R, π x = z := by
  obtain ⟨z, R', rfl⟩ := List.exists_cons_of_ne_nil hR
  have := h.1.infix (l₁ := [x, z]) ⟨A, R', by simp [hl]⟩
  exact ⟨z, by simp, by simpa using this⟩

theorem IsCycleList.mem_of_succ_mem [Finite X] {φ : Equiv.Perm X} {l : List X} (h : IsCycleList φ l)
    {x : X} (hx : φ x ∈ l) : x ∈ l := by
  have := (h.sameCycle_iff (x := φ x) (y := x) hx).mp
  exact this (by rw [Equiv.Perm.sameCycle_apply_left])

theorem takeWhile_of_all_not {p : X → Bool} {B : List X} (h : ∀ b ∈ B, ¬ p b = true) :
    B.takeWhile p = [] ∧ B.dropWhile p = B := by
  cases B with
  | nil => simp
  | cons b B =>
    have := h b (by simp)
    simp [this]

variable [Fintype X] [DecidableEq X]

theorem faceTail_eq_dropLast {φ : Equiv.Perm X} {l : List X} (h : IsCycleList φ l) {x : X}
    (hx : l.getLast? = some x) : faceTail φ x = l.dropLast := by
  have h' := h
  obtain ⟨hne, hnd, hstep⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  have hle : l.length ≤ Fintype.card X := hnd.length_le_card
  have hxl : x = l[l.length - 1]'(by omega) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
    exact (Option.some.inj hx).symm
  have hg : ∀ i (hi : i < l.length), (φ ^ (i + 1)) x = l[i] := by
    intro i hi
    rw [hxl, h'.pow_getElem (i + 1) (l.length - 1) (by omega)]
    have hidx : (l.length - 1 + (i + 1)) % l.length = i := by
      rw [show l.length - 1 + (i + 1) = i + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    simp only [hidx]
  unfold faceTail
  set L := (List.range (Fintype.card X)).map fun i => (φ ^ (i + 1)) x with hL
  have hLlen : L.length = Fintype.card X := by simp [hL]
  have hLi : ∀ i (hi : i < L.length), L[i] = (φ ^ (i + 1)) x := by
    intro i hi; simp [hL]
  have htake : L.take (l.length - 1) = l.dropLast := by
    apply List.ext_getElem
    · simp [hLlen]; omega
    · intro i h1 h2
      have hi : i < l.length := by simp at h2; omega
      simp only [List.getElem_take, List.getElem_dropLast]
      rw [hLi _ (by omega), hg i hi]
  have hsplit : L = l.dropLast ++ L.drop (l.length - 1) := by
    rw [← htake]; exact (List.take_append_drop _ _).symm
  have hdrop : L.drop (l.length - 1) = x :: L.drop (l.length - 1 + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), hLi _ (by omega), hg _ (by omega), ← hxl]
  have hall : ∀ a ∈ l.dropLast, (decide (a ≠ x)) = true := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hi' : i < l.length - 1 := by simpa using hi
    simp only [List.getElem_dropLast, decide_eq_true_eq]
    rw [hxl]
    intro heq
    have := (hnd.getElem_inj_iff).mp heq
    omega
  rw [hsplit, List.takeWhile_append_of_pos hall, hdrop]
  simp

end generic

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem gluePhi_inl_of_notMem {M : QMap D} (h : M.GlueHyp) {t : Step} (ht : M.Adm t) {d : D}
    (hd : d ∉ M.outerList) :
    gluePhi M t (Sum.inl d) = Sum.inl (M.B.toCombinatorialMap.faceSucc d) := by
  show glueRho M t (Sum.inl (M.B.toCombinatorialMap.faceSucc d)) = _
  apply glueRho_fix_inl h ht
  intro hmem
  exact hd (h.outer_cycle.mem_of_succ_mem hmem)

theorem newF_head {n : ℕ} (h : n ≠ 0) : ∃ F, newF n = ⟨0, by omega⟩ :: F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  have : (newF k.succ).head? = some ⟨0, by omega⟩ := by
    simp [newF, List.finRange_succ]
  exact List.head?_eq_some_iff.mp this

theorem newB_getLast {n : ℕ} (h : n ≠ 0) : (newB n).getLast? = some ⟨1, by omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  simp [newB, List.finRange_succ]

theorem newF_one_list : newF 1 = [⟨0, by omega⟩] := by decide

theorem newB_one_list : newB 1 = [⟨1, by omega⟩] := by decide

end QMap

end BipolarBusemann

end
