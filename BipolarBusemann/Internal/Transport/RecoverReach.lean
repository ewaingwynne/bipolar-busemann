module

public import Mathlib
public import BipolarBusemann.Internal.Transport.Shift

/-!
# Reach bounds for the read sets (packet LL-T3, finite combinatorics)

* `Rule.mvOf_mem`: the dart produced by a move (R2 or R3) lies in the read set, or is the reverse of a
  dart of the read set;
* `Rule.readGood_of_orbits`: if the root `d` is in `A.Reach t` and the face orbits of `d` and of its reverse
  have length at most `M`, then everything read at `d` lies in `A.Reach (t + M + 2)`;
* `Rule.ReadGood.mono`: monotonicity in the radius.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Rule

open Internal.LocalLimit.Ball

variable {D : Type} [Fintype D] [DecidableEq D]

theorem ReadGood.mono {A : RFMapOn D} {ρ ρ' : ℕ} {d : D} (h : ReadGood A ρ d) (hρ : ρ ≤ ρ') :
    ReadGood A ρ' d := fun x hx => ⟨Reach_mono A hρ (h x hx).1, Reach_mono A hρ (h x hx).2⟩

theorem Reach_phi (A : RFMapOn D) {s : ℕ} {x : D} (hx : x ∈ A.Reach s) :
    A.phiPerm x ∈ A.Reach (s + 1) := by
  rw [RFMapOn.phiPerm_apply]
  exact Reach_rotInv A (mem_Reach_succ_self A hx)

theorem Reach_phi_iter (A : RFMapOn D) {s : ℕ} {x : D} (hx : x ∈ A.Reach s) (i : ℕ) :
    (⇑A.phiPerm)^[i] x ∈ A.Reach (s + i) := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Reach_phi A ih

/-- The dart produced by a move lies in the read set, or is the reverse of a dart of it. -/
theorem mvOf_mem (fw : Bool) (A : RFMapOn D) {v : D} (h : mvOf fw A = some v) :
    v ∈ rotSet A ∪ phiSet A ∨ ∃ x ∈ rotSet A ∪ phiSet A, v = A.edgeInv x := by
  have hrot : ∀ (σ : Equiv.Perm D) (x : D) (i : ℕ), σ.SameCycle x ((⇑σ)^[i] x) := fun σ x i =>
    ⟨(i : ℤ), by simp [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
  cases fw
  · -- pred
    simp only [mvOf, Bool.false_eq_true, ↓reduceIte] at h
    unfold Rule.pred at h
    cases hs : Rule.step A with
    | none => simp [hs] at h
    | some st =>
      cases st with
      | east =>
        simp only [hs, Option.some.injEq] at h
        right
        exact ⟨_, Or.inl (Or.inl (hrot A.rot A.root _)), h.symm⟩
      | face x y =>
        simp only [hs, Option.some.injEq] at h
        left
        exact Or.inr (Or.inl (by rw [← h]; exact hrot A.phiPerm (A.edgeInv A.root) _))
  · -- succ
    simp only [mvOf, ↓reduceIte] at h
    unfold Rule.succ at h
    cases h1 : A.tail A.root
    · simp [h1] at h
    · cases h2 : A.tail (A.phiPerm A.root)
      · simp only [h1, h2, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at h
        right
        exact ⟨_, Or.inr (Or.inr (hrot A.phiPerm A.root _)), h.symm⟩
      · simp only [h1, h2, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at h
        left
        refine Or.inl (Or.inr ?_)
        rw [← h]
        have := hrot A.rot⁻¹ (A.edgeInv A.root)
          ((firstIdx fun i => A.tail ((⇑A.rot⁻¹)^[i] (A.edgeInv A.root)) = false) - 1)
        exact Equiv.Perm.sameCycle_inv.mp this

/-- **Reach bound.**  If the root `d` is in `A.Reach t` and the face orbits of `d` and of its reverse have
length at most `M`, everything read at `d` is in `A.Reach (t + M + 2)`. -/
theorem readGood_of_orbits (A : RFMapOn D) {t M : ℕ} {d : D} (hd : d ∈ A.Reach t)
    (h1 : ∀ y, A.phiPerm.SameCycle (A.edgeInv d) y → ∃ i < M, y = (⇑A.phiPerm)^[i] (A.edgeInv d))
    (h2 : ∀ y, A.phiPerm.SameCycle d y → ∃ i < M, y = (⇑A.phiPerm)^[i] d) :
    ReadGood A (t + M + 2) d := by
  have hed : A.edgeInv d ∈ A.Reach (t + 1) := mem_Reach_succ_self A hd
  have hin : ∀ {s : ℕ} {x : D}, x ∈ A.Reach s → x ∈ A.Reach (t + M + 2) → True := fun _ _ => trivial
  have key : ∀ {s : ℕ} {x : D}, x ∈ A.Reach s → s + 1 ≤ t + M + 2 →
      x ∈ A.Reach (t + M + 2) ∧ A.edgeInv x ∈ A.Reach (t + M + 2) := by
    intro s x hx hs
    exact ⟨Reach_mono A (by omega) hx, Reach_mono A hs (mem_Reach_succ_self A hx)⟩
  intro x hx
  rcases hx with (hx | hx) | (hx | hx)
  · obtain ⟨i, -, hi⟩ := Equiv.Perm.SameCycle.exists_pow_eq' (show A.rot.SameCycle d x from hx)
    rw [← hi]
    exact key (Reach_rot_pow A t hd i) (by omega)
  · obtain ⟨i, -, hi⟩ := Equiv.Perm.SameCycle.exists_pow_eq'
      (show A.rot.SameCycle (A.edgeInv d) x from hx)
    rw [← hi]
    exact key (Reach_rot_pow A (t + 1) hed i) (by omega)
  · obtain ⟨i, hiM, rfl⟩ := h1 x hx
    have := Reach_phi_iter A hed i
    exact key this (by omega)
  · obtain ⟨i, hiM, rfl⟩ := h2 x hx
    have := Reach_phi_iter A hd i
    exact key this (by omega)

end Rule

end BipolarBusemann

end
