module

public import Mathlib

/-!
# Scan order along a permutation cycle (packet CG6, part 1)

For a permutation `ρ` of a finite type and a dart `a`, `scanIdx ρ a x` is the least `k ≥ 1` with
`(ρ ^ k) a = x` (the position of `x` when the cycle of `a` is scanned starting after `a`).  The
abstract local lemma `scan_colour` says: if a colouring `c` of the cycle is constant along `ρ`
except at the two special darts `a` (after which it is `true`) and `p` (after which it is `false`),
then for every other `x` of the cycle `c x = true` exactly when `x` comes before `p` in the scan.

It is applied with `ρ = rot⁻¹` to the side colouring at the vertices of a path (see
`LeftmostLocal`).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann

namespace CutGlue

section Scan

variable {α : Type*} [Finite α] (ρ : Equiv.Perm α)

/-- The scan position: the least `k ≥ 1` with `(ρ ^ k) a = x` (and `0` if there is none). -/
def scanIdx (a x : α) : ℕ :=
  if h : ∃ k, 1 ≤ k ∧ (ρ ^ k) a = x then Nat.find h else 0

variable {ρ}

theorem exists_scan {a x : α} (h : ρ.SameCycle a x) : ∃ k, 1 ≤ k ∧ (ρ ^ k) a = x := by
  obtain ⟨i, hi, _, hx⟩ := h.exists_pow_eq''
  exact ⟨i, hi, hx⟩

theorem scanIdx_spec {a x : α} (h : ρ.SameCycle a x) :
    1 ≤ scanIdx ρ a x ∧ (ρ ^ scanIdx ρ a x) a = x := by
  have he := exists_scan h
  unfold scanIdx
  rw [dif_pos he]
  exact Nat.find_spec he

theorem scanIdx_min {a x : α} {k : ℕ} (hk : 1 ≤ k) (hlt : k < scanIdx ρ a x) :
    (ρ ^ k) a ≠ x := by
  intro heq
  have he : ∃ k, 1 ≤ k ∧ (ρ ^ k) a = x := ⟨k, hk, heq⟩
  unfold scanIdx at hlt
  rw [dif_pos he] at hlt
  exact Nat.find_min he hlt ⟨hk, heq⟩

theorem scanIdx_le {a x : α} {k : ℕ} (hk : 1 ≤ k) (heq : (ρ ^ k) a = x) :
    scanIdx ρ a x ≤ k := by
  by_contra hlt
  exact scanIdx_min hk (not_le.mp hlt) heq

theorem pow_add_period {a : α} (h : ρ.SameCycle a a) (j : ℕ) :
    (ρ ^ (j + scanIdx ρ a a)) a = (ρ ^ j) a := by
  rw [pow_add, Equiv.Perm.mul_apply, (scanIdx_spec h).2]

/-- Every element of the cycle other than `a` is scanned before the scan returns to `a`. -/
theorem scanIdx_lt_period {a x : α} (h : ρ.SameCycle a x) (hxa : x ≠ a) :
    scanIdx ρ a x < scanIdx ρ a a := by
  have haa : ρ.SameCycle a a := Equiv.Perm.SameCycle.refl _ _
  obtain ⟨h1, h2⟩ := scanIdx_spec h
  by_contra hge
  push_neg at hge
  set k := scanIdx ρ a x
  set m := scanIdx ρ a a
  obtain ⟨hm1, -⟩ := scanIdx_spec haa
  have e : (ρ ^ (k - m)) a = x := by
    have := pow_add_period haa (k - m)
    rw [Nat.sub_add_cancel hge] at this
    rw [← this, h2]
  rcases Nat.eq_zero_or_pos (k - m) with h0 | h0
  · rw [h0] at e
    exact hxa (by simpa using e.symm)
  · exact scanIdx_min h0 (by omega) e |>.elim

theorem pow_injective_aux {a : α} (h : ρ.SameCycle a a) {i j : ℕ} (hij : i < j)
    (hj : j < scanIdx ρ a a) (heq : (ρ ^ i) a = (ρ ^ j) a) : False := by
  have e : (ρ ^ (j - i)) a = a := by
    have h1 : (ρ ^ j) a = (ρ ^ i) ((ρ ^ (j - i)) a) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
    rw [h1] at heq
    exact ((ρ ^ i).injective heq).symm
  exact scanIdx_min (k := j - i) (by omega) (by omega) e

variable (c : α → Bool) (a p : α)

/-- The abstract local lemma: a colouring that is constant along the scan except right after `a`
(where it is `true`) and right after `p` (where it is `false`) is `true` exactly before `p`. -/
theorem scan_colour (hap : ρ.SameCycle a p)
    (H1 : ∀ x, ρ.SameCycle a x → x ≠ a → x ≠ p → c (ρ x) = c x)
    (H2 : c (ρ a) = true) (H3 : p ≠ a → c (ρ p) = false)
    {x : α} (hx : ρ.SameCycle a x) (hxa : x ≠ a) (hxp : x ≠ p) :
    c x = true ↔ scanIdx ρ a x < scanIdx ρ a p := by
  have haa : ρ.SameCycle a a := Equiv.Perm.SameCycle.refl _ _
  have hm := scanIdx_spec haa
  obtain ⟨hx1, hx2⟩ := scanIdx_spec hx
  obtain ⟨hp1, hp2⟩ := scanIdx_spec hap
  have hxm := scanIdx_lt_period hx hxa
  have step : ∀ j, ρ.SameCycle a ((ρ ^ j) a) := fun j =>
    (Equiv.Perm.sameCycle_pow_right (n := j)).mpr (Equiv.Perm.SameCycle.refl ρ a)
  by_cases hpa : p = a
  · -- all darts other than `a` are `true` and before `p = a`
    subst hpa
    have key : ∀ j, 1 ≤ j → j < scanIdx ρ p p → c ((ρ ^ j) p) = true := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        intro _
        simpa using H2
      | succ j hj ih =>
        intro hlt
        have h' := ih (by omega)
        have e : (ρ ^ (j + 1)) p = ρ ((ρ ^ j) p) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [e, H1 _ (step j) (scanIdx_min hj (by omega)) (scanIdx_min hj (by omega)), h']
    have := key _ hx1 hxm
    rw [hx2] at this
    exact ⟨fun _ => hxm, fun _ => this⟩
  · have hpm := scanIdx_lt_period hap hpa
    by_cases hlt : scanIdx ρ a x < scanIdx ρ a p
    · -- before `p`: true
      have key : ∀ j, 1 ≤ j → j ≤ scanIdx ρ a p → c ((ρ ^ j) a) = true := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => intro _; simpa using H2
        | succ j hj ih =>
          intro hle
          have h' := ih (by omega)
          have e : (ρ ^ (j + 1)) a = ρ ((ρ ^ j) a) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          rw [e, H1 _ (step j) (scanIdx_min hj (by omega)) (scanIdx_min hj (by omega)), h']
      have := key _ hx1 hlt.le
      rw [hx2] at this
      exact ⟨fun _ => hlt, fun _ => this⟩
    · -- after `p`: false
      have hgt : scanIdx ρ a p < scanIdx ρ a x := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
        · exact h
        · exact absurd (by rw [← hx2, ← hp2, h]) hxp
      have key : ∀ j, scanIdx ρ a p + 1 ≤ j → j < scanIdx ρ a a → c ((ρ ^ j) a) = false := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base =>
          intro _
          have e : (ρ ^ (scanIdx ρ a p + 1)) a = ρ p := by
            rw [pow_succ', Equiv.Perm.mul_apply, hp2]
          rw [e]; exact H3 hpa
        | succ j hj ih =>
          intro hlt'
          have h' := ih (by omega)
          have e : (ρ ^ (j + 1)) a = ρ ((ρ ^ j) a) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          have hne1 : (ρ ^ j) a ≠ a := scanIdx_min (by omega) (by omega)
          have hne2 : (ρ ^ j) a ≠ p := by
            intro heq
            rw [← hp2] at heq
            exact pow_injective_aux haa (by omega : scanIdx ρ a p < j) (by omega) heq.symm
          rw [e, H1 _ (step j) hne1 hne2, h']
      have := key _ hgt hxm
      rw [hx2] at this
      constructor
      · intro h; rw [this] at h; exact absurd h (by decide)
      · intro h; exact absurd h hlt

end Scan

end CutGlue

end BipolarBusemann

end
