module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQGen

/-!
# Orbit lists of a permutation (packet K5b, part 5)

`orbitList π y = [y, π y, …, π^(p-1) y]` for the minimal period `p` of `y`: an `IsCycleList` whose members are the
points of the cycle of `y`.  Used to read the face cycle of `α l` as a list.
-/

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D]

/-- The cycle of `y` under `π` as a list, starting at `y`. -/
noncomputable def orbitList (π : Equiv.Perm D) (y : D) : List D :=
  (List.range (Function.minimalPeriod π y)).map fun i => π^[i] y

theorem orbitList_length (π : Equiv.Perm D) (y : D) :
    (orbitList π y).length = Function.minimalPeriod π y := by simp [orbitList]

theorem orbitList_getElem (π : Equiv.Perm D) (y : D) (i : ℕ) (hi : i < (orbitList π y).length) :
    (orbitList π y)[i] = π^[i] y := by simp [orbitList]

theorem orbitList_isCycleList (π : Equiv.Perm D) (y : D) : IsCycleList π (orbitList π y) := by
  have hp : 0 < Function.minimalPeriod π y := CycleChanges.minimalPeriod_pos π y
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := orbitList_length π y; rw [h] at this; simp at this; omega
  · unfold orbitList
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj hij
    exact Function.iterate_injOn_Iio_minimalPeriod (f := π) (x := y)
      (by simpa using hi) (by simpa using hj) hij
  · intro i hi
    rw [orbitList_getElem _ _ _ hi, orbitList_getElem _ _ _ (Nat.mod_lt _ (by omega))]
    rw [← Function.iterate_succ_apply' π i y]
    have hlen := orbitList_length π y
    rw [hlen] at hi ⊢
    by_cases h : i + 1 < Function.minimalPeriod π y
    · rw [Nat.mod_eq_of_lt h]
    · have : i + 1 = Function.minimalPeriod π y := by omega
      rw [Nat.succ_eq_add_one, this, Nat.mod_self, Function.iterate_minimalPeriod]; rfl

theorem mem_orbitList_iff (π : Equiv.Perm D) (y z : D) : z ∈ orbitList π y ↔ π.SameCycle y z := by
  have hp := CycleChanges.minimalPeriod_pos π y
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    rw [Equiv.Perm.iterate_eq_pow]; exact ⟨i, by simp⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    unfold orbitList
    refine List.mem_map.mpr ⟨k % Function.minimalPeriod π y, List.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]

theorem orbitList_head (π : Equiv.Perm D) (y : D) : (orbitList π y).head? = some y := by
  have hp := CycleChanges.minimalPeriod_pos π y
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Function.minimalPeriod π y ≠ 0)
  simp [orbitList, hk, List.range_succ_eq_map]

theorem orbitList_last (π : Equiv.Perm D) (y : D) :
    (orbitList π y).getLast? = some (π.symm y) := by
  have hp := CycleChanges.minimalPeriod_pos π y
  have hlen := orbitList_length π y
  rw [List.getLast?_eq_getElem?, hlen, List.getElem?_eq_getElem (by omega),
    orbitList_getElem _ _ _ (by omega)]
  congr 1
  rw [Equiv.eq_symm_apply]
  have := CycleChanges.iterate_sub_one_eq π y
  exact this

end QMap

end BipolarBusemann

end
