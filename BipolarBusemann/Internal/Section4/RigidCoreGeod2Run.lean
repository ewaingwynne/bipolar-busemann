module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeod2Path

/-!
# Rigidity core (packet RIGID-CORE), round 3, part 2: the extreme outgoing dart is not in the sector

Stage-level facts about the rotation at one vertex.  For darts `A`, `T` with `rot ^ n A = T` (`n` minimal):

* `rightRun_not_sector`: if `A` is a present forward dart and `T` is not one or is rightmost, then some
  rightmost present forward dart at the vertex is not strictly inside the sector from `A` to `T` (going to the
  right from `A` through present forward darts one meets a rightmost one before entering the sector);
* `leftRun_not_sector`: if `T` is a present forward dart and `A` is not one, then some leftmost present forward
  dart at the vertex is not strictly inside the sector from `A` to `T`.

These give the barrier case of the local rule for the q-most geodesics.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

theorem rc_rightNb_eq_rot_inv {s : KState} (hs : Good s) (d : Fin (2 * s.E.length)) :
    s.rightNb d.1 = some ((kmapCM s hs).rot⁻¹ d).1 := by
  unfold KState.rightNb
  rw [phi?_eq hs ⟨d.1 ^^^ 1, xor1_lt d.2⟩, phi_xor_eq_rot_inv hs d]

/-- **The rightmost run.** -/
theorem rightRun_not_sector {s : KState} (hs : Good s) (A T : Fin (2 * s.E.length)) {n : ℕ}
    (hn0 : 0 < n) (hnT : ((kmapCM s hs).rot ^ n) A = T)
    (hmin : ∀ j, 0 < j → j < n → ((kmapCM s hs).rot ^ j) A ≠ T)
    (hA : s.presentFwd A.1 = true) (hT : s.presentFwd T.1 = true → s.isRightOut T.1 = true) :
    ∃ d : Fin (2 * s.E.length), s.vt d.1 = s.vt A.1 ∧ s.presentFwd d.1 = true ∧
      s.isRightOut d.1 = true ∧ ∀ j, 0 < j → j < n → ((kmapCM s hs).rot ^ j) A ≠ d := by
  classical
  set R := (kmapCM s hs).rot with hR
  have hstep : ∀ i, ((R⁻¹) ^ (i + 1)) A = R⁻¹ (((R⁻¹) ^ i) A) := fun i => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hpres : ∀ i, (∀ l < i, s.isRightOut (((R⁻¹) ^ l) A).1 = false) →
      s.presentFwd (((R⁻¹) ^ i) A).1 = true := by
    intro i
    induction i with
    | zero => intro _; simpa using hA
    | succ i ih =>
      intro h
      have hp := ih (fun l hl => h l (by omega))
      have hnr := h i (by omega)
      have hrn := rc_rightNb_eq_rot_inv hs (((R⁻¹) ^ i) A)
      rw [← hR, ← hstep] at hrn
      by_contra hc
      have hc' : s.presentFwd (((R⁻¹) ^ (i + 1)) A).1 = false := by simpa using hc
      have key : s.isRightOut (((R⁻¹) ^ i) A).1 = true := by
        unfold KState.isRightOut
        rw [hp, hrn]
        simp only [hc', Bool.not_false, Bool.or_true, Bool.true_and]
      rw [key] at hnr
      exact absurd hnr (by simp)
  obtain ⟨i0, hi0⟩ : ∃ i0, ((R⁻¹) ^ i0) A = T := by
    have h1 : R.SameCycle A T := ⟨(n : ℤ), by simpa using hnT⟩
    exact (Equiv.Perm.sameCycle_inv.2 h1).exists_nat_pow_eq
  have hex : ∃ k, s.isRightOut (((R⁻¹) ^ k) A).1 = true := by
    by_contra hno
    push Not at hno
    have hall : ∀ l, s.isRightOut (((R⁻¹) ^ l) A).1 = false := fun l => by simpa using hno l
    have := hpres i0 (fun l _ => hall l)
    rw [hi0] at this
    have h2 := hT this
    rw [← hi0, hall i0] at h2
    exact absurd h2 (by simp)
  have hk := Nat.find_spec hex
  have hlt : ∀ l < Nat.find hex, s.isRightOut (((R⁻¹) ^ l) A).1 = false := fun l hl => by
    simpa using Nat.find_min hex hl
  have hneA : ∀ j, 0 < j → j < n → (R ^ j) A ≠ A := by
    intro j hj hjn hEq
    have h1 : (R ^ (n - j)) A = T := by
      have h2 : (R ^ n) A = (R ^ (n - j)) ((R ^ j) A) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [← hnT, h2, hEq]
    exact hmin (n - j) (by omega) (by omega) h1
  have hinv : ∀ i, i ≤ Nat.find hex → ∀ j, 0 < j → j < n → (R ^ j) A ≠ ((R⁻¹) ^ i) A := by
    intro i
    induction i with
    | zero => intro _ j hj hjn; simpa using hneA j hj hjn
    | succ i ih =>
      intro hi j hj hjn hEq
      rw [hstep] at hEq
      have h1 : ((R⁻¹) ^ i) A = (R ^ (j + 1)) A := by
        rw [pow_succ', Equiv.Perm.mul_apply, hEq]; simp
      rcases Nat.lt_or_ge (j + 1) n with h | h
      · exact ih (by omega) (j + 1) (by omega) h h1.symm
      · have hjn' : j + 1 = n := by omega
        rw [hjn', hnT] at h1
        have hp := hpres i (fun l hl => hlt l (by omega))
        rw [h1] at hp
        have h2 := hT hp
        rw [← h1, hlt i (by omega)] at h2
        exact absurd h2 (by simp)
  refine ⟨((R⁻¹) ^ Nat.find hex) A, ?_, hpres _ hlt, hk, hinv _ le_rfl⟩
  have h1 := vt_rot_pow hs (((R⁻¹) ^ Nat.find hex) A) (Nat.find hex)
  rw [← hR] at h1
  have h2 : (R ^ Nat.find hex) (((R⁻¹) ^ Nat.find hex) A) = A := by
    rw [inv_pow]; simp
  rw [h2] at h1
  exact h1.symm

/-- **The leftmost run.** -/
theorem leftRun_not_sector {s : KState} (hs : Good s) (A T : Fin (2 * s.E.length)) {n : ℕ}
    (hnT : ((kmapCM s hs).rot ^ n) A = T)
    (hmin : ∀ j, 0 < j → j < n → ((kmapCM s hs).rot ^ j) A ≠ T)
    (hT : s.presentFwd T.1 = true) (hA : s.presentFwd A.1 = false) :
    ∃ d : Fin (2 * s.E.length), s.vt d.1 = s.vt T.1 ∧ s.presentFwd d.1 = true ∧
      s.isLeftOut d.1 = true ∧ ∀ j, 0 < j → j < n → ((kmapCM s hs).rot ^ j) A ≠ d := by
  classical
  set R := (kmapCM s hs).rot with hR
  have hstep : ∀ i, (R ^ (i + 1)) T = R ((R ^ i) T) := fun i => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hpres : ∀ i, (∀ l < i, s.isLeftOut ((R ^ l) T).1 = false) →
      s.presentFwd ((R ^ i) T).1 = true := by
    intro i
    induction i with
    | zero => intro _; simpa using hT
    | succ i ih =>
      intro h
      have hp := ih (fun l hl => h l (by omega))
      have hnr := h i (by omega)
      have hrn := leftNb_eq_rot hs ((R ^ i) T)
      rw [← hR, ← hstep] at hrn
      by_contra hc
      have hc' : s.presentFwd ((R ^ (i + 1)) T).1 = false := by simpa using hc
      have key : s.isLeftOut ((R ^ i) T).1 = true := by
        unfold KState.isLeftOut
        rw [hp, hrn]
        simp only [hc', Bool.not_false, Bool.or_true, Bool.true_and]
      rw [key] at hnr
      exact absurd hnr (by simp)
  obtain ⟨i0, hi0⟩ : ∃ i0, (R ^ i0) T = A := by
    have h1 : R.SameCycle A T := ⟨(n : ℤ), by simpa using hnT⟩
    exact h1.symm.exists_nat_pow_eq
  have hex : ∃ k, s.isLeftOut ((R ^ k) T).1 = true := by
    by_contra hno
    push Not at hno
    have hall : ∀ l, s.isLeftOut ((R ^ l) T).1 = false := fun l => by simpa using hno l
    have := hpres i0 (fun l _ => hall l)
    rw [hi0, hA] at this
    exact absurd this (by simp)
  have hk := Nat.find_spec hex
  have hlt : ∀ l < Nat.find hex, s.isLeftOut ((R ^ l) T).1 = false := fun l hl => by
    simpa using Nat.find_min hex hl
  have hinv : ∀ i, i ≤ Nat.find hex → (∀ j, 0 < j → j < n → (R ^ j) A ≠ (R ^ i) T) ∧
      (R ^ i) T ≠ A := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun j hj hjn => by simpa using hmin j hj hjn, fun h => ?_⟩
      have : (R ^ 0) T = T := by simp
      rw [this] at h
      rw [h, hA] at hT
      exact absurd hT (by simp)
    | succ i ih =>
      intro hi
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      refine ⟨fun j hj hjn hEq => ?_, fun h => ?_⟩
      · rw [hstep] at hEq
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ', Equiv.Perm.mul_apply] at hEq
        have h1 : (R ^ j') A = (R ^ i) T := R.injective hEq
        rcases Nat.eq_zero_or_pos j' with rfl | hj'
        · exact ih2 (by simpa using h1.symm)
        · exact ih1 j' hj' (by omega) h1
      · have hp := hpres (i + 1) (fun l hl => hlt l (by omega))
        rw [h, hA] at hp
        exact absurd hp (by simp)
  refine ⟨(R ^ Nat.find hex) T, ?_, hpres _ hlt, hk, (hinv _ le_rfl).1⟩
  have := vt_rot_pow hs T (Nat.find hex)
  rw [← hR] at this
  exact this

end BipolarBusemann.Internal.Section4

end
