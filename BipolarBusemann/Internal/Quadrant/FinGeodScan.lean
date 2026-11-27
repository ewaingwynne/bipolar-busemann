module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodRestrict

/-!
# The scan order is preserved by a restriction (packet G3, part 5b)

For `IsRestriction M M' ι`, `ρ = M.rot⁻¹` and `ρ' = M'.rot⁻¹`, the scan positions
`scanIdx ρ (ι a) (ι x)` and `scanIdx ρ' a x` are related by a strictly increasing function, hence
`scan_lt_iff`: for `x` and `y` in the cycle of `a`, `x` is scanned before `y` in `M'` iff `ι x` is
scanned before `ι y` in `M`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
  {ι : Fin N' ↪ Fin N}

/-- The first return of `rot⁻¹` to the range of `ι` is `ι ∘ rot'⁻¹`. -/
theorem inv_firstReturn (hR : IsRestriction M M' ι) (d : Fin N') :
    ∃ k, 0 < k ∧ (M.toCombinatorialMap.rot⁻¹ ^ k) (ι d) = ι (M'.toCombinatorialMap.rot⁻¹ d) ∧
      ∀ j, 0 < j → j < k → (M.toCombinatorialMap.rot⁻¹ ^ j) (ι d) ∉ Set.range ι := by
  obtain ⟨k, hk0, hk, hmin⟩ := hR.2.1 (M'.toCombinatorialMap.rot⁻¹ d)
  have hk' : (M.toCombinatorialMap.rot ^ k) (ι (M'.toCombinatorialMap.rot⁻¹ d)) = ι d := by
    rw [← Equiv.Perm.iterate_eq_pow]
    have : M'.rot (M'.toCombinatorialMap.rot⁻¹ d) = d := by simp
    rw [hk, this]
  have e : (M.toCombinatorialMap.rot⁻¹ ^ k) (ι d) = ι (M'.toCombinatorialMap.rot⁻¹ d) := by
    rw [← hk', inv_pow, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  refine ⟨k, hk0, e, fun j hj hjk ⟨y, hy⟩ => ?_⟩
  apply hmin (k - j) (by omega) (by omega)
  refine ⟨y, ?_⟩
  have h1 : (M.toCombinatorialMap.rot ^ j) ((M.toCombinatorialMap.rot ^ (k - j))
      (ι (M'.toCombinatorialMap.rot⁻¹ d))) = ι d := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hjk.le]; exact hk'
  have h2 : (M.toCombinatorialMap.rot⁻¹ ^ j) (ι d) =
      (M.toCombinatorialMap.rot ^ (k - j)) (ι (M'.toCombinatorialMap.rot⁻¹ d)) := by
    rw [inv_pow, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact h1.symm
  rw [hy, h2, Equiv.Perm.iterate_eq_pow]

/-- The return time of `rot⁻¹` from `ι d` to the range of `ι`. -/
def retK (hR : IsRestriction M M' ι) (d : Fin N') : ℕ := (inv_firstReturn hR d).choose

theorem retK_pos (hR : IsRestriction M M' ι) (d : Fin N') : 0 < retK hR d :=
  (inv_firstReturn hR d).choose_spec.1

theorem retK_eq (hR : IsRestriction M M' ι) (d : Fin N') :
    (M.toCombinatorialMap.rot⁻¹ ^ retK hR d) (ι d) = ι (M'.toCombinatorialMap.rot⁻¹ d) :=
  (inv_firstReturn hR d).choose_spec.2.1

theorem retK_min (hR : IsRestriction M M' ι) (d : Fin N') {j : ℕ} (h0 : 0 < j) (hj : j < retK hR d) :
    (M.toCombinatorialMap.rot⁻¹ ^ j) (ι d) ∉ Set.range ι :=
  (inv_firstReturn hR d).choose_spec.2.2 j h0 hj

/-- The `ρ`-time of `n` steps of `ρ'` from `a`. -/
def tm (hR : IsRestriction M M' ι) (a : Fin N') : ℕ → ℕ
  | 0 => 0
  | n + 1 => tm hR a n + retK hR ((M'.toCombinatorialMap.rot⁻¹ ^ n) a)

theorem tm_apply (hR : IsRestriction M M' ι) (a : Fin N') (n : ℕ) :
    (M.toCombinatorialMap.rot⁻¹ ^ tm hR a n) (ι a) = ι ((M'.toCombinatorialMap.rot⁻¹ ^ n) a) := by
  induction n with
  | zero => simp [tm]
  | succ n ih =>
    rw [tm, Nat.add_comm (tm hR a n), pow_add, Equiv.Perm.mul_apply, ih, retK_eq, pow_succ',
      Equiv.Perm.mul_apply]

theorem tm_lt_succ (hR : IsRestriction M M' ι) (a : Fin N') (n : ℕ) :
    tm hR a n < tm hR a (n + 1) := by
  have := retK_pos hR ((M'.toCombinatorialMap.rot⁻¹ ^ n) a)
  simp only [tm]; omega

theorem tm_strictMono (hR : IsRestriction M M' ι) (a : Fin N') : StrictMono (tm hR a) :=
  strictMono_nat_of_lt_succ (tm_lt_succ hR a)

theorem le_tm (hR : IsRestriction M M' ι) (a : Fin N') (n : ℕ) : n ≤ tm hR a n :=
  (tm_strictMono hR a).le_apply

/-- A time `j` at which the `ρ`-orbit of `ι a` is in the range of `ι` is some `tm n`. -/
theorem exists_tm_of_mem_range (hR : IsRestriction M M' ι) (a : Fin N') {j : ℕ}
    (hj : (M.toCombinatorialMap.rot⁻¹ ^ j) (ι a) ∈ Set.range ι) : ∃ n, tm hR a n = j := by
  have hex : ∃ n, j < tm hR a (n + 1) := ⟨j, by have := le_tm hR a (j + 1); omega⟩
  set n := Nat.find hex with hn
  have h1 : j < tm hR a (n + 1) := Nat.find_spec hex
  have h2 : tm hR a n ≤ j := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]; simp [tm]
    · have := Nat.find_min hex (m := n - 1) (by omega)
      have e : n - 1 + 1 = n := by omega
      rw [e] at this; omega
  refine ⟨n, ?_⟩
  by_contra hne
  set r := j - tm hR a n with hr
  have hr0 : 0 < r := by omega
  have hrk : r < retK hR ((M'.toCombinatorialMap.rot⁻¹ ^ n) a) := by
    have : tm hR a (n + 1) = tm hR a n + retK hR ((M'.toCombinatorialMap.rot⁻¹ ^ n) a) := rfl
    omega
  have hj' : (M.toCombinatorialMap.rot⁻¹ ^ r) (ι ((M'.toCombinatorialMap.rot⁻¹ ^ n) a)) =
      (M.toCombinatorialMap.rot⁻¹ ^ j) (ι a) := by
    rw [← tm_apply hR a n, ← Equiv.Perm.mul_apply, ← pow_add]
    congr 2; omega
  exact retK_min hR _ hr0 hrk (hj' ▸ hj)

/-- The scan position in `M` is `tm` of the scan position in `M'`. -/
theorem scanIdx_restrict (hR : IsRestriction M M' ι) {a x : Fin N'}
    (h : M'.toCombinatorialMap.rot⁻¹.SameCycle a x) :
    scanIdx M.toCombinatorialMap.rot⁻¹ (ι a) (ι x) =
      tm hR a (scanIdx M'.toCombinatorialMap.rot⁻¹ a x) := by
  obtain ⟨h1, h2⟩ := scanIdx_spec h
  set n := scanIdx M'.toCombinatorialMap.rot⁻¹ a x with hn
  have hT : (M.toCombinatorialMap.rot⁻¹ ^ tm hR a n) (ι a) = ι x := by rw [tm_apply, h2]
  have hpos : 1 ≤ tm hR a n := by have := le_tm hR a n; omega
  apply le_antisymm (scanIdx_le hpos hT)
  by_contra hlt
  push_neg at hlt
  set j := scanIdx M.toCombinatorialMap.rot⁻¹ (ι a) (ι x) with hj
  have hm : M.toCombinatorialMap.rot⁻¹.SameCycle (ι a) (ι x) := by
    refine ⟨(tm hR a n : ℤ), ?_⟩
    simpa using hT
  obtain ⟨hj1, hj2⟩ := scanIdx_spec hm
  obtain ⟨m, hm'⟩ := exists_tm_of_mem_range hR a (j := j) ⟨x, by rw [hj2]⟩
  have hmn : m < n := (tm_strictMono hR a).lt_iff_lt.mp (by rw [hm']; exact hlt)
  have hm0 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [tm] at hm'; omega
    · exact h0
  have hxm : (M'.toCombinatorialMap.rot⁻¹ ^ m) a = x := by
    apply ι.injective
    rw [← tm_apply hR a m, hm', hj2]
  exact scanIdx_min hm0 hmn hxm

/-- The scan order of `M'` is the scan order of `M` on the images. -/
theorem scan_lt_iff (hR : IsRestriction M M' ι) {a x y : Fin N'}
    (hx : M'.toCombinatorialMap.rot⁻¹.SameCycle a x) (hy : M'.toCombinatorialMap.rot⁻¹.SameCycle a y) :
    scanIdx M.toCombinatorialMap.rot⁻¹ (ι a) (ι x) < scanIdx M.toCombinatorialMap.rot⁻¹ (ι a) (ι y) ↔
      scanIdx M'.toCombinatorialMap.rot⁻¹ a x < scanIdx M'.toCombinatorialMap.rot⁻¹ a y := by
  rw [scanIdx_restrict hR hx, scanIdx_restrict hR hy]
  exact (tm_strictMono hR a).lt_iff_lt

end FinGeod

end BipolarBusemann

end
