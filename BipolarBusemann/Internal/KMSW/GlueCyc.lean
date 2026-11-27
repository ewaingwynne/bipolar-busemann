module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QMap

/-!
# Cycle lists of a permutation (packet K4b)

Generic facts on `QMap.IsCycleList`: iterating `φ` along the list, membership in the cycle, and the
equivalence with the chain formulation `IsChain` used when a permutation is spliced.
-/

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D : Type*}


theorem IsCycleList.succ_mem {φ : Equiv.Perm D} {l : List D} (h : IsCycleList φ l) {x : D}
    (hx : x ∈ l) : φ x ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [h.2.2 i hi]
  exact List.getElem_mem _

theorem IsCycleList.pow_getElem {φ : Equiv.Perm D} {l : List D} (h : IsCycleList φ l) (k i : ℕ)
    (hi : i < l.length) : (φ ^ k) l[i] = l[(i + k) % l.length]'(Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, h.2.2 _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_add_mod, add_assoc]

theorem IsCycleList.sameCycle {φ : Equiv.Perm D} {l : List D} (h : IsCycleList φ l) {x y : D}
    (hx : x ∈ l) (hy : y ∈ l) : φ.SameCycle x y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  refine ⟨((j + l.length - i : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, h.pow_getElem _ _ hi]
  have : (i + (j + l.length - i)) % l.length = j := by
    rw [show i + (j + l.length - i) = j + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simp only [this]

theorem IsCycleList.pow_mem {φ : Equiv.Perm D} {l : List D} (h : IsCycleList φ l) {x : D}
    (hx : x ∈ l) (k : ℕ) : (φ ^ k) x ∈ l := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact h.succ_mem ih

theorem IsCycleList.mem_of_sameCycle [Finite D] {φ : Equiv.Perm D} {l : List D} (h : IsCycleList φ l) {x y : D}
    (hx : x ∈ l) (hxy : φ.SameCycle x y) : y ∈ l := by
  obtain ⟨k, hk⟩ := hxy.exists_pow_eq'
  rw [← hk.2]
  exact h.pow_mem hx k

theorem IsCycleList.sameCycle_iff [Finite D] {φ : Equiv.Perm D} {l : List D} (h : IsCycleList φ l) {x y : D}
    (hx : x ∈ l) : φ.SameCycle x y ↔ y ∈ l :=
  ⟨h.mem_of_sameCycle hx, fun hy => h.sameCycle hx hy⟩

end QMap

end BipolarBusemann

end
