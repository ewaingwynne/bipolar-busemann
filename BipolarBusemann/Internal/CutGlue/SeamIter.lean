/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Maps.CycleChanges

/-!
# Iterates along a shape (packet CG7, part 1)

Elementary index facts for a `Shape π b y a c`: the iterates `π^[i] y` are pairwise distinct for
`i < a + c`, every element of the cycle of `y` is one of them, and the first `a` are in `b` and the
last `c` are not.  These are used to index the external face of a bipolar map (the forward run `UL`
and the backward run `LR`) in the construction of the glue of two maps along a seam.
-/

@[expose] public section

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function

section Iter

variable {α : Type*} {π : Perm α} {b : α → Prop} {y : α} {a c : ℕ}

theorem shape_period [Finite α] (h : Shape π b y a c) : minimalPeriod π y = a + c := h.2.2.1.symm ▸ rfl

theorem shape_wrap [Finite α] (h : Shape π b y a c) : π^[a + c] y = y := by
  rw [← shape_period h]; exact iterate_minimalPeriod

theorem shape_inj [Finite α] (h : Shape π b y a c) {i j : ℕ} (hi : i < a + c) (hj : j < a + c)
    (hij : π^[i] y = π^[j] y) : i = j := by
  rw [← shape_period h] at hi hj
  exact iterate_injOn_Iio_minimalPeriod hi hj hij

theorem shape_mem [Finite α] (h : Shape π b y a c) {d : α} (hd : π.SameCycle y d) :
    ∃ n < a + c, π^[n] y = d := by
  rw [← shape_period h]
  exact (sameCycle_iff_exists_lt π y d).mp hd

theorem shape_sameCycle (π : Perm α) (y : α) (n : ℕ) : π.SameCycle y (π^[n] y) := by
  rw [Equiv.Perm.iterate_eq_pow]; exact Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)

theorem shape_b_lt (h : Shape π b y a c) {i : ℕ} (hi : i < a) : b (π^[i] y) := h.2.2.2.1 i hi

theorem shape_nb (h : Shape π b y a c) {j : ℕ} (hj : j < c) : ¬ b (π^[a + j] y) :=
  h.2.2.2.2 j hj

theorem shape_pos_a (h : Shape π b y a c) : 0 < a := h.1

theorem shape_pos_c (h : Shape π b y a c) : 0 < c := h.2.1

/-- Iterates of the shape with index in the cyclic range `a + c`. -/
theorem shape_iterate_mod [Finite α] (h : Shape π b y a c) (n : ℕ) : π^[n] y = π^[n % (a + c)] y := by
  rw [← shape_period h, iterate_mod_minimalPeriod_eq]

end Iter

end CutGlue

end BipolarBusemann
