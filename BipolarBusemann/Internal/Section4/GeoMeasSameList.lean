module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cycles

/-!
# Cyclic successors under list surgery (packet HREG-S1, part 2a)

Generic facts on `CycPart.nxt`, the cyclic successor in a list, used to compare the `phi`-cycles of a state with
those of a later state of the same start.  `face_surg`: the outer cycle `P ++ C ++ Q` of a state is replaced, by a
face step, by `P ++ A ++ Q ++ T`, and the block `C` moves to the new face cycle `U ++ C ++ W`; the successor of every
old dart is unchanged except at the two first darts `C.head` and `Q.head`.  `east_surg`: the insertion of a block
`X` into `A ++ B` changes the successor only at `B.head`.
-/

@[expose] public section

namespace BipolarBusemann

namespace CycPart

theorem nxt_append_left_same {A B : List ℕ} {p : ℕ} (hp : p ∈ A) (h : A.idxOf p + 1 < A.length) :
    nxt (A ++ B) p = nxt A p := by
  unfold nxt
  rw [List.idxOf_append_of_mem hp, List.length_append, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem nxt_append_right_same {A B : List ℕ} {p : ℕ} (hp : p ∉ A)
    (h : B.idxOf p + 1 < B.length) : nxt (A ++ B) p = nxt B p := by
  unfold nxt
  rw [List.idxOf_append_of_notMem hp, List.length_append,
    show A.length + B.idxOf p + 1 = A.length + (B.idxOf p + 1) by omega,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show A.length ≤ A.length + (B.idxOf p + 1) by omega)]

theorem nxt_append_last {A B : List ℕ} {p : ℕ} (hp : p ∈ A) (h : A.idxOf p + 1 = A.length)
    (hB : B ≠ []) : nxt (A ++ B) p = B.headD 0 := by
  unfold nxt
  have hBp : 0 < B.length := List.length_pos_of_ne_nil hB
  rw [List.idxOf_append_of_mem hp, List.length_append, h, Nat.mod_eq_of_lt (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl A.length)]
  cases B with
  | nil => exact absurd rfl hB
  | cons b B => simp

theorem nxt_last_eq {l : List ℕ} {p : ℕ} (hp : p ∈ l) (h : l.idxOf p + 1 = l.length) :
    nxt l p = l.headD 0 := by
  unfold nxt
  rw [h, Nat.mod_self]
  cases l with
  | nil => simp at hp
  | cons b B => simp


theorem face_surg {P C Q A T U W : List ℕ} {B : ℕ}
    (hnd : (P ++ (C ++ Q)).Nodup) (hC : C ≠ []) (hQ : Q ≠ [])
    (hlt : ∀ p ∈ P ++ (C ++ Q), p < B) (hA : ∀ x ∈ A, B ≤ x) (hU : ∀ x ∈ U, B ≤ x)
    (hPT : T = [] ∨ P = []) {p : ℕ} (hp : p ∈ P ++ (C ++ Q))
    (hC0 : nxt (P ++ (C ++ Q)) p ≠ C.headD 0) (hQ0 : nxt (P ++ (C ++ Q)) p ≠ Q.headD 0) :
    (p ∈ P ++ (A ++ (Q ++ T)) ∧ nxt (P ++ (A ++ (Q ++ T))) p = nxt (P ++ (C ++ Q)) p) ∨
    (p ∈ U ++ (C ++ W) ∧ nxt (U ++ (C ++ W)) p = nxt (P ++ (C ++ Q)) p) := by
  obtain ⟨hPn, hCQn, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨hCn, hQn, hd2⟩ := List.nodup_append.mp hCQn
  have hPC : ∀ ⦃x⦄, x ∈ P → x ∈ C → False := fun x hx hy => hd x hx x (List.mem_append_left _ hy) rfl
  have hPQ : ∀ ⦃x⦄, x ∈ P → x ∈ Q → False := fun x hx hy => hd x hx x (List.mem_append_right _ hy) rfl
  have hCQ : ∀ ⦃x⦄, x ∈ C → x ∈ Q → False := fun x hx hy => hd2 x hx x hy rfl
  have hpB := hlt p hp
  have hpA : p ∉ A := fun h => by have := hA p h; omega
  have hpU : p ∉ U := fun h => by have := hU p h; omega
  rcases List.mem_append.mp hp with hpP | hp'
  · left
    refine ⟨List.mem_append_left _ hpP, ?_⟩
    have hi := List.idxOf_lt_length_iff.mpr hpP
    by_cases hlast : P.idxOf p + 1 < P.length
    · rw [nxt_append_left_same hpP hlast, nxt_append_left_same hpP hlast]
    · exfalso
      apply hC0
      rw [nxt_append_last hpP (by omega) (List.append_ne_nil_of_left_ne_nil hC _)]
      cases C with
      | nil => exact absurd rfl hC
      | cons c C => simp
  · rcases List.mem_append.mp hp' with hpC | hpQ
    · right
      have hpP : p ∉ P := fun h => hPC h hpC
      refine ⟨List.mem_append_right _ (List.mem_append_left _ hpC), ?_⟩
      have hi := List.idxOf_lt_length_iff.mpr hpC
      by_cases hlast : C.idxOf p + 1 < C.length
      · have h1 : (C ++ Q).idxOf p + 1 < (C ++ Q).length := by
          rw [List.idxOf_append_of_mem hpC, List.length_append]; omega
        have h2 : (C ++ W).idxOf p + 1 < (C ++ W).length := by
          rw [List.idxOf_append_of_mem hpC, List.length_append]; omega
        rw [nxt_append_right_same hpU h2, nxt_append_left_same hpC hlast,
          nxt_append_right_same hpP h1, nxt_append_left_same hpC hlast]
      · exfalso
        apply hQ0
        have h1 : (C ++ Q).idxOf p + 1 < (C ++ Q).length := by
          have := List.length_pos_of_ne_nil hQ
          rw [List.idxOf_append_of_mem hpC, List.length_append]; omega
        rw [nxt_append_right_same hpP h1, nxt_append_last hpC (by omega) hQ]
    · left
      have hpP : p ∉ P := fun h => hPQ h hpQ
      have hpC : p ∉ C := fun h => hCQ h hpQ
      refine ⟨List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hpQ)), ?_⟩
      have hi := List.idxOf_lt_length_iff.mpr hpQ
      by_cases hlast : Q.idxOf p + 1 < Q.length
      · have h1 : (C ++ Q).idxOf p + 1 < (C ++ Q).length := by
          rw [List.idxOf_append_of_notMem hpC, List.length_append]; omega
        have h2 : (A ++ (Q ++ T)).idxOf p + 1 < (A ++ (Q ++ T)).length := by
          rw [List.idxOf_append_of_notMem hpA, List.idxOf_append_of_mem hpQ]
          simp only [List.length_append]; omega
        have h3 : (Q ++ T).idxOf p + 1 < (Q ++ T).length := by
          rw [List.idxOf_append_of_mem hpQ]; simp only [List.length_append]; omega
        rw [nxt_append_right_same hpP h1, nxt_append_right_same hpC hlast,
          nxt_append_right_same hpP h2, nxt_append_right_same hpA h3,
          nxt_append_left_same hpQ hlast]
      · have hl' : Q.idxOf p + 1 = Q.length := by omega
        have e1 : nxt (P ++ (C ++ Q)) p = (P ++ (C ++ Q)).headD 0 :=
          nxt_last_eq hp (by
            rw [List.idxOf_append_of_notMem hpP, List.idxOf_append_of_notMem hpC]
            simp only [List.length_append]; omega)
        cases P with
        | nil =>
          exfalso
          apply hC0
          rw [e1]
          cases C with
          | nil => exact absurd rfl hC
          | cons c C => simp
        | cons a P' =>
          have hT : T = [] := by
            rcases hPT with h | h
            · exact h
            · exact absurd h (List.cons_ne_nil _ _)
          subst hT
          rw [e1]
          have hmem' : p ∈ a :: P' ++ (A ++ (Q ++ [])) :=
            List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hpQ))
          rw [nxt_last_eq hmem' (by
            rw [List.idxOf_append_of_notMem hpP, List.idxOf_append_of_notMem hpA,
              List.idxOf_append_of_mem hpQ]
            simp only [List.length_append, List.length_nil]; omega)]
          simp

theorem east_surg {A B X : List ℕ} {K : ℕ} (hnd : (A ++ B).Nodup) (hA : A ≠ []) (hB : B ≠ [])
    (hlt : ∀ p ∈ A ++ B, p < K) (hX : ∀ x ∈ X, K ≤ x) {p : ℕ} (hp : p ∈ A ++ B)
    (h0 : nxt (A ++ B) p ≠ B.headD 0) :
    p ∈ A ++ (X ++ B) ∧ nxt (A ++ (X ++ B)) p = nxt (A ++ B) p := by
  obtain ⟨hAn, hBn, hd⟩ := List.nodup_append.mp hnd
  have hpK := hlt p hp
  have hpX : p ∉ X := fun h => by have := hX p h; omega
  rcases List.mem_append.mp hp with hpA | hpB
  · refine ⟨List.mem_append_left _ hpA, ?_⟩
    have hi := List.idxOf_lt_length_iff.mpr hpA
    by_cases hlast : A.idxOf p + 1 < A.length
    · rw [nxt_append_left_same hpA hlast, nxt_append_left_same hpA hlast]
    · exfalso
      apply h0
      rw [nxt_append_last hpA (by omega) hB]
  · have hpA : p ∉ A := fun h => hd p h p hpB rfl
    refine ⟨List.mem_append_right _ (List.mem_append_right _ hpB), ?_⟩
    have hi := List.idxOf_lt_length_iff.mpr hpB
    by_cases hlast : B.idxOf p + 1 < B.length
    · have h1 : (X ++ B).idxOf p + 1 < (X ++ B).length := by
        rw [List.idxOf_append_of_notMem hpX, List.length_append]; omega
      rw [nxt_append_right_same hpA hlast, nxt_append_right_same hpA h1,
        nxt_append_right_same hpX hlast]
    · have hl' : B.idxOf p + 1 = B.length := by omega
      rw [nxt_last_eq hp (by
        rw [List.idxOf_append_of_notMem hpA]; simp only [List.length_append]; omega)]
      rw [nxt_last_eq (List.mem_append_right _ (List.mem_append_right _ hpB)) (by
        rw [List.idxOf_append_of_notMem hpA, List.idxOf_append_of_notMem hpX]
        simp only [List.length_append]; omega)]
      cases A with
      | nil => exact absurd rfl hA
      | cons a A' => simp

end CycPart

end BipolarBusemann

end
