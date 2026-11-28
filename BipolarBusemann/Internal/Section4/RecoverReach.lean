module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RecoverChain
public import BipolarBusemann.Internal.Transport.RecoverReach

/-!
# Half-plane recovery (packet W1): reach bounds for the one-sided read sets

* `ReadGoodS.mono`, `ReadGoodR.mono`: monotonicity in the radius;
* `readGoodS_of_orbit`, `readGoodR_of_orbit`: if the root is in `A.Reach t` and the face orbit that is read
  has length at most `M`, everything read lies in `A.Reach (t + M + 2)`;
* `ReadGoodS.succ_mem`: the dart produced by R3 at a good root lies in the radius-`ρ` ball.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Rule BipolarBusemann.Internal.LocalLimit.Ball

variable {D : Type} [Fintype D] [DecidableEq D]

theorem ReadGoodS.mono {A : RFMapOn D} {ρ ρ' : ℕ} {d : D} (h : ReadGoodS A ρ d) (hρ : ρ ≤ ρ') :
    ReadGoodS A ρ' d := fun x hx => ⟨Reach_mono A hρ (h x hx).1, Reach_mono A hρ (h x hx).2⟩

theorem ReadGoodR.mono {A : RFMapOn D} {ρ ρ' : ℕ} {d : D} (h : ReadGoodR A ρ d) (hρ : ρ ≤ ρ') :
    ReadGoodR A ρ' d := fun x hx => ⟨Reach_mono A hρ (h x hx).1, Reach_mono A hρ (h x hx).2⟩

theorem rotSet_reach (A : RFMapOn D) {t : ℕ} {d : D} (hd : d ∈ A.Reach t) :
    ∀ x ∈ rotSet (A.withRoot d), x ∈ A.Reach (t + 1) ∧ A.edgeInv x ∈ A.Reach (t + 2) := by
  have hed : A.edgeInv d ∈ A.Reach (t + 1) := mem_Reach_succ_self A hd
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i, -, hi⟩ := Equiv.Perm.SameCycle.exists_pow_eq' (show A.rot.SameCycle d x from hx)
    rw [← hi]
    have h1 := Reach_mono A (Nat.le_succ t) (Reach_rot_pow A t hd i)
    exact ⟨h1, mem_Reach_succ_self A h1⟩
  · obtain ⟨i, -, hi⟩ := Equiv.Perm.SameCycle.exists_pow_eq'
      (show A.rot.SameCycle (A.edgeInv d) x from hx)
    rw [← hi]
    have h1 := Reach_rot_pow A (t + 1) hed i
    exact ⟨h1, mem_Reach_succ_self A h1⟩

/-- **Reach bound for R3.** -/
theorem readGoodS_of_orbit (A : RFMapOn D) {t M : ℕ} {d : D} (hd : d ∈ A.Reach t)
    (h : A.tail (A.phiPerm d) = false → ∀ y, A.phiPerm.SameCycle d y →
      ∃ i < M, y = (⇑A.phiPerm)^[i] d) :
    ReadGoodS A (t + M + 2) d := by
  intro x hx
  rcases hx with hx | hx
  · have := rotSet_reach A hd x hx
    exact ⟨Reach_mono A (by omega) this.1, Reach_mono A (by omega) this.2⟩
  · obtain ⟨hc, hsc⟩ := hx
    obtain ⟨i, hiM, rfl⟩ := h hc x hsc
    have := Reach_phi_iter A hd i
    exact ⟨Reach_mono A (by omega) this, Reach_mono A (by omega) (mem_Reach_succ_self A this)⟩

/-- **Reach bound for R1.** -/
theorem readGoodR_of_orbit (A : RFMapOn D) {t M : ℕ} {d : D} (hd : d ∈ A.Reach t)
    (h : A.tail (A.phiPerm (A.edgeInv d)) = true → ∀ y, A.phiPerm.SameCycle (A.edgeInv d) y →
      ∃ i < M, y = (⇑A.phiPerm)^[i] (A.edgeInv d)) :
    ReadGoodR A (t + M + 2) d := by
  have hed : A.edgeInv d ∈ A.Reach (t + 1) := mem_Reach_succ_self A hd
  intro x hx
  rcases hx with hx | hx
  · have := rotSet_reach A hd x hx
    exact ⟨Reach_mono A (by omega) this.1, Reach_mono A (by omega) this.2⟩
  · obtain ⟨hc, hsc⟩ := hx
    obtain ⟨i, hiM, rfl⟩ := h hc x hsc
    have := Reach_phi_iter A hed i
    exact ⟨Reach_mono A (by omega) this, Reach_mono A (by omega) (mem_Reach_succ_self A this)⟩

/-- The dart produced by R3 lies in the read set, or is the reverse of a dart of it. -/
theorem succ_mem_readSet (B : RFMapOn D) {v : D} (hv : Rule.succ B = some v) :
    v ∈ rotSet B ∨ ∃ x ∈ phiL B, v = B.edgeInv x := by
  have hrot : ∀ (σ : Equiv.Perm D) (x : D) (i : ℕ), σ.SameCycle x ((⇑σ)^[i] x) := fun σ x i =>
    ⟨(i : ℤ), by simp [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
  unfold Rule.succ at hv
  by_cases h1 : B.tail B.root = false
  · simp [h1] at hv
  · have h1' : B.tail B.root = true := by simpa using h1
    by_cases h2 : B.tail (B.phiPerm B.root) = false
    · simp only [h1', h2, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at hv
      exact Or.inr ⟨_, ⟨h2, hrot _ _ _⟩, hv.symm⟩
    · simp only [h1', h2, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at hv
      refine Or.inl ?_
      rw [← hv]
      refine Or.inr ?_
      exact Equiv.Perm.sameCycle_inv.mp (hrot B.rot⁻¹ (B.edgeInv B.root) _)

/-- The dart produced by R3 at a good root lies in the radius-`ρ` ball. -/
theorem ReadGoodS.succ_mem {A : RFMapOn D} {ρ : ℕ} {d v : D} (hg : ReadGoodS A ρ d)
    (hv : Rule.succ (A.withRoot d) = some v) : v ∈ A.Reach ρ := by
  rcases succ_mem_readSet _ hv with h | ⟨x, hx, rfl⟩
  · exact (hg v (Or.inl h)).1
  · exact (hg x (Or.inr hx)).2

end BipolarBusemann.Internal.Section4.Recover

end

end
