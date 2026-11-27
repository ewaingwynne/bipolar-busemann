module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.Connector

/-!
# The connector in the form used by the middle phase of Lemma A.1

* `exists_stepConnector_norm`: Lemma C with the norm `‖g‖` of `ℤ × ℤ`;
* `stepResidue_free_segment`: if a free segment of `i` support steps has displacement `g`, a
  connector of length `T` with `d ∣ i + T` and `p ∣ d` satisfies the residue hypothesis for `-g`;
* `stepConnector_back`: the connector bringing the walk back, of exactly the prescribed length `T`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann.Infrastructure.Arith

namespace BipolarBusemann.Internal.LocalLimit

open BipolarBusemann

theorem norm_eq_supNat (g : ℤ × ℤ) : ‖g‖ = (supNat g : ℝ) := by
  simp [Prod.norm_def, supNat, Int.norm_eq_abs, Nat.cast_max]

theorem supNat_neg (g : ℤ × ℤ) : supNat (-g) = supNat g := by
  simp [supNat]

/-- **Lemma C with the norm of `ℤ × ℤ`.** -/
theorem exists_stepConnector_norm (W : Weights) (Y : Finset Step)
    (hY : (Y : Set Step) ⊆ stepSupport W) :
    ∃ (A₀ : Finset Step) (C₀ : ℕ), (Y : Set Step) ⊆ A₀ ∧ (A₀ : Set Step) ⊆ stepSupport W ∧
      ∀ (g : ℤ × ℤ) (hg : g ∈ stepLattice W) (T : ℕ), (C₀ : ℝ) * (‖g‖ + 1) ≤ T →
        (T : ZMod (stepPeriod W)) = stepResidue W ⟨g, hg⟩ →
        ∃ l : List Step, l.length = T ∧ (∀ x ∈ l, x ∈ A₀) ∧ (l.map Step.vec).sum = g := by
  obtain ⟨A₀, C₀, h1, h2, h3⟩ := exists_stepConnector W Y hY
  refine ⟨A₀, C₀, h1, h2, fun g hg T hT hρ => h3 g hg T ?_ hρ⟩
  rw [norm_eq_supNat] at hT
  exact_mod_cast hT

/-- Residue bookkeeping: a free segment of `i` support steps with displacement `g`, and a
connector length `T` with `d ∣ i + T`, `p ∣ d`: then `T ≡ ρ(-g) (mod p)`. -/
theorem stepResidue_free_segment (W : Weights) (l : List Step)
    (hl : ∀ x ∈ l, x ∈ stepSupport W) {d T : ℕ} (hd : stepPeriod W ∣ d)
    (hdT : d ∣ l.length + T) :
    (T : ZMod (stepPeriod W)) =
      stepResidue W ⟨-(l.map Step.vec).sum,
        neg_mem (mem_stepLattice_of_walk (W := W) ⟨l, rfl, hl, rfl⟩)⟩ := by
  have hw : StepWalk (stepSupport W) l.length (l.map Step.vec).sum := ⟨l, rfl, hl, rfl⟩
  have h1 := stepResidue_of_walk W hw
  have h2 : stepResidue W (-⟨(l.map Step.vec).sum, mem_stepLattice_of_walk hw⟩) =
      -(l.length : ZMod (stepPeriod W)) := by rw [stepResidue_neg, h1]
  have h3 : ((l.length + T : ℕ) : ZMod (stepPeriod W)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (hd.trans hdT)
  push_cast at h3
  change _ = stepResidue W (-⟨(l.map Step.vec).sum, mem_stepLattice_of_walk hw⟩)
  rw [h2]
  exact eq_neg_of_add_eq_zero_right h3

/-- **The connector back.**  There are a finite `A₀ ⊆ Σ` containing `Y` and `C₀` such that: after a
free segment `l` of support steps, for every `T ≥ C₀ (‖displacement‖ + 1)` and a multiple `d` of the
period with `d ∣ |l| + T`, there are exactly `T` steps of `A₀` bringing the walk back to the start. -/
theorem stepConnector_back (W : Weights) (Y : Finset Step) (hY : (Y : Set Step) ⊆ stepSupport W) :
    ∃ (A₀ : Finset Step) (C₀ : ℕ), (Y : Set Step) ⊆ A₀ ∧ (A₀ : Set Step) ⊆ stepSupport W ∧
      ∀ (l : List Step), (∀ x ∈ l, x ∈ stepSupport W) → ∀ {d T : ℕ}, stepPeriod W ∣ d →
        d ∣ l.length + T → C₀ * (supNat (l.map Step.vec).sum + 1) ≤ T →
        ∃ l' : List Step, l'.length = T ∧ (∀ x ∈ l', x ∈ A₀) ∧
          (l.map Step.vec).sum + (l'.map Step.vec).sum = 0 := by
  obtain ⟨A₀, C₀, h1, h2, h3⟩ := exists_stepConnector W Y hY
  refine ⟨A₀, C₀, h1, h2, fun l hl d T hd hdT hT => ?_⟩
  have hw : StepWalk (stepSupport W) l.length (l.map Step.vec).sum := ⟨l, rfl, hl, rfl⟩
  have hg := mem_stepLattice_of_walk hw
  obtain ⟨l', e1, e2, e3⟩ := h3 (-(l.map Step.vec).sum) (neg_mem hg) T
    (by rwa [supNat_neg]) (stepResidue_free_segment W l hl hd hdT)
  exact ⟨l', e1, e2, by rw [e3]; exact add_neg_cancel _⟩

end BipolarBusemann.Internal.LocalLimit

end

end
