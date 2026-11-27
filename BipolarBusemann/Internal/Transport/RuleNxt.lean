module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cycles
public import BipolarBusemann.Frozen.KMSW.KState_phi_opt
public import BipolarBusemann.Frozen.KMSW.KState_cycles

/-!
# Cyclic successors in appended lists (packet LL-T1)

The cyclic successor `CycPart.nxt` of an element of a block of an appended list `A ++ B ++ C` is the successor
inside the block, unless the element is the last of its block.
-/

@[expose] public section

namespace BipolarBusemann

namespace CycPart

theorem rl_getElem_mid (A B C : List ℕ) {i : ℕ} (hi : i < B.length)
    (h : A.length + i < (A ++ B ++ C).length) : (A ++ B ++ C)[A.length + i]'h = B[i] := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem rl_nxt_mid {A B C : List ℕ} (hnd : (A ++ B ++ C).Nodup) {d : ℕ} (hd : d ∈ B)
    (hl : B.getLast? ≠ some d) : nxt (A ++ B ++ C) d = nxt B d := by
  have hnB : B.Nodup := hnd.sublist (by
    exact (List.sublist_append_right A B).trans (List.sublist_append_left _ C))
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hi1 : i + 1 < B.length := by
    by_contra hcon
    apply hl
    have : i = B.length - 1 := by omega
    subst this
    rw [List.getLast?_eq_getElem?]
    simp [List.getElem?_eq_getElem hi]
  have hlen : A.length + i < (A ++ B ++ C).length := by simp; omega
  have e1 : B[i] = (A ++ B ++ C)[A.length + i]'hlen := (rl_getElem_mid A B C hi hlen).symm
  have h1 := nxt_getElem hnd hlen
  rw [← e1] at h1
  have hlen2 : A.length + i + 1 < (A ++ B ++ C).length := by simp; omega
  have e2 := rl_getElem_mid A B C hi1 (by simpa [Nat.add_assoc] using hlen2)
  have h2 := nxt_getElem hnB hi
  simp only [Nat.mod_eq_of_lt hlen2, Nat.mod_eq_of_lt hi1] at h1 h2
  rw [h1, h2]
  exact e2

theorem rl_nxt_left {B C : List ℕ} (hnd : (B ++ C).Nodup) {d : ℕ} (hd : d ∈ B)
    (hl : B.getLast? ≠ some d) : nxt (B ++ C) d = nxt B d := by
  simpa using rl_nxt_mid (A := []) (B := B) (C := C) (by simpa using hnd) hd hl

theorem rl_nxt_right {A B : List ℕ} (hnd : (A ++ B).Nodup) {d : ℕ} (hd : d ∈ B)
    (hl : B.getLast? ≠ some d) : nxt (A ++ B) d = nxt B d := by
  simpa using rl_nxt_mid (A := A) (B := B) (C := []) (by simpa using hnd) hd hl

/-- `nxt` of an element followed by another one inside the list. -/
theorem rl_nxt_pair {l X Y : List ℕ} {a b : ℕ} (hnd : l.Nodup) (h : l = X ++ a :: b :: Y) :
    nxt l a = b := by
  subst h
  have hi : X.length < (X ++ a :: b :: Y).length := by simp
  have e1 : (X ++ a :: b :: Y)[X.length]'hi = a := by simp
  have hi2 : X.length + 1 < (X ++ a :: b :: Y).length := by simp
  have e2 : (X ++ a :: b :: Y)[X.length + 1]'hi2 = b := by simp
  have h1 := nxt_getElem hnd hi
  rw [e1] at h1
  simp only [Nat.mod_eq_of_lt hi2] at h1
  rw [h1, e2]

/-- `nxt` of the last element is the first element. -/
theorem rl_nxt_last {l X : List ℕ} {a b : ℕ} (hnd : l.Nodup) (h : l = b :: X ++ [a]) :
    nxt l a = b := by
  subst h
  have hnd' : (b :: X ++ [a]).Nodup := hnd
  have hi : (b :: X).length < (b :: X ++ [a]).length := by simp
  have e1 : (b :: X ++ [a])[(b :: X).length]'hi = a := by simp
  have h1 := nxt_getElem hnd' hi
  rw [e1] at h1
  have : ((b :: X).length + 1) % (b :: X ++ [a]).length = 0 := by simp
  simp only [this] at h1
  simpa using h1

end CycPart

namespace KState

theorem rl_phi?_of_mem {s : KState} (hnd : s.cycles.flatten.Nodup) {c : List ℕ} (hc : c ∈ s.cycles)
    {d : ℕ} (hd : d ∈ c) : s.phi? d = some (CycPart.nxt c d) :=
  CycPart.succIn_of_mem hnd hc hd

end KState

end BipolarBusemann

end
