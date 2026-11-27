module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.ConnectorRoute

/-!
# Non-vacuity of the connector: an explicit `Weights`

`exampleWeights` has `ω₂,₃ = ω₃,₂ = 1/3`, `η = 1` and all other weights `0` (the instance of the
audit AU-W1).  Its support is `{(1,-1), (-2,1), (-1,2)}`; the functional `3x + 2y mod 5` takes the
value `1` on each, so the period is `5` (`exampleWeights_period`).  The connector theorems of
`Connector.lean` apply to it (`exampleWeights_connector`), and `exampleWeights_residue_east`
evaluates the residue homomorphism on the east step.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open BipolarBusemann BipolarBusemann.Internal.LocalLimit BipolarBusemann.Infrastructure.Arith

namespace BipolarBusemann.Internal.LocalLimit.ConnectorExample

def exampleω (a b : ℕ+) : ℝ≥0 := if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then (3 : ℝ≥0)⁻¹ else 0

theorem exampleω_eq_zero {a b : ℕ+} (h : ¬ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))) : exampleω a b = 0 := by
  simp [exampleω, h]

theorem tsum_example (f : ℕ+ × ℕ+ → ℝ≥0∞) (h : ∀ p, p ≠ ((2 : ℕ+), (3 : ℕ+)) → p ≠ ((3 : ℕ+), (2 : ℕ+)) →
    f p = 0) : ∑' p, f p = f (2, 3) + f (3, 2) := by
  rw [tsum_eq_sum (s := {((2 : ℕ+), (3 : ℕ+)), ((3 : ℕ+), (2 : ℕ+))})]
  · rw [Finset.sum_pair (by decide)]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact h p hp.1 hp.2

theorem tsum_example_zero (f : ℕ+ × ℕ+ → ℝ≥0∞) (h : ∀ p : ℕ+ × ℕ+, ¬ ((p.1 = 2 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 2)) → f p = 0) :
    ∑' p, f p = f (2, 3) + f (3, 2) :=
  tsum_example f fun p h1 h2 => h p (by
    rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact h1 (Prod.ext a b)
    · exact h2 (Prod.ext a b))

theorem third_sum : (3 : ℝ≥0∞)⁻¹ + 2 * 3⁻¹ = 1 := by
  have h3 : (3 : ℝ≥0∞) * 3⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (3 : ℝ≥0∞)⁻¹ + 2 * 3⁻¹ = (1 + 2) * 3⁻¹ := by ring
    _ = 3 * 3⁻¹ := by norm_num
    _ = 1 := h3

def exampleWeights : Weights where
  ω := exampleω
  η := 1
  η_pos := one_pos
  nonDiag := ⟨2, 3, by decide, by simp [exampleω]⟩
  sum_left := by
    rw [tsum_example_zero]
    · simp [exampleω]
      exact third_sum
    · intro p hp
      simp [exampleω_eq_zero hp]
  sum_right := by
    rw [tsum_example_zero]
    · simp [exampleω]
      rw [add_comm]; exact third_sum
    · intro p hp
      simp [exampleω_eq_zero hp]
  moment := by
    rw [tsum_example_zero]
    · simp [exampleω]
      constructor <;>
      refine ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩) (by simp) <;>
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)
    · intro p hp
      simp [exampleω_eq_zero hp]


theorem exampleWeights_support (s : Step) :
    s ∈ stepSupport exampleWeights ↔ s = .east ∨ s = .face 2 1 ∨ s = .face 1 2 := by
  cases s with
  | east => simp [east_mem_stepSupport]
  | face x y =>
    rw [face_mem_stepSupport_iff]
    simp only [exampleWeights, exampleω]
    have h2 : ∀ y : ℕ, y.succPNat = 2 ↔ y = 1 := fun y => by rw [← PNat.coe_inj]; simp
    have h3 : ∀ y : ℕ, y.succPNat = 3 ↔ y = 2 := fun y => by rw [← PNat.coe_inj]; simp
    simp only [h2, h3]
    by_cases h : (y = 1 ∧ x = 2) ∨ (y = 2 ∧ x = 1)
    · simp only [h, ↓reduceIte, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true, true_iff]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_or]
      refine ⟨by simp, ?_, ?_⟩
      · intro e; simp at e; exact h (Or.inl ⟨e.2, e.1⟩)
      · intro e; simp at e; exact h (Or.inr ⟨e.2, e.1⟩)

/-- the invariant `φ(x, y) = 3x + 2y mod 5` -/
def exampleφ (g : ℤ × ℤ) : ZMod 5 := 3 * (g.1 : ZMod 5) + 2 * (g.2 : ZMod 5)

theorem exampleφ_step {s : Step} (hs : s ∈ stepSupport exampleWeights) : exampleφ (Step.vec s) = 1 := by
  rcases (exampleWeights_support s).1 hs with rfl | rfl | rfl <;> simp [exampleφ, Step.vec] <;> decide

theorem exampleφ_walk (l : List Step) (hl : ∀ x ∈ l, x ∈ stepSupport exampleWeights) :
    exampleφ (l.map Step.vec).sum = (l.length : ZMod 5) := by
  induction l with
  | nil => simp [exampleφ]
  | cons a l ih =>
    have h1 := exampleφ_step (hl a (by simp))
    have h2 := ih fun x hx => hl x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : ∀ g h : ℤ × ℤ, exampleφ (g + h) = exampleφ g + exampleφ h := by
      intro g h; simp [exampleφ]; ring
    rw [this, h1, h2]; push_cast; ring

theorem exampleWeights_period : stepPeriod exampleWeights = 5 := by
  apply Nat.dvd_antisymm
  · have hE := east_mem_stepSupport exampleWeights
    have h1 : Step.face 2 1 ∈ stepSupport exampleWeights := (exampleWeights_support _).2 (by simp)
    have h2 : Step.face 1 2 ∈ stepSupport exampleWeights := (exampleWeights_support _).2 (by simp)
    exact stepPeriod_dvd_of_closed exampleWeights [.east, .east, .east, .face 2 1, .face 1 2]
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by simp [Step.vec])
  · exact dvd_period_of_forall_closed (fun n ⟨l, hl1, hl2, hl3⟩ => by
      have := exampleφ_walk l hl2
      rw [hl3, hl1] at this
      simp [exampleφ] at this
      exact (ZMod.natCast_eq_zero_iff n 5).1 this.symm)

/-- The connector applies to the explicit instance. -/
theorem exampleWeights_connector :
    ∃ (A₀ : Finset Step) (C₀ : ℕ), (A₀ : Set Step) ⊆ stepSupport exampleWeights ∧
      ∀ (g : ℤ × ℤ) (hg : g ∈ stepLattice exampleWeights) (T : ℕ), C₀ * (supNat g + 1) ≤ T →
        (T : ZMod (stepPeriod exampleWeights)) = stepResidue exampleWeights ⟨g, hg⟩ →
        ∃ l : List Step, l.length = T ∧ (∀ x ∈ l, x ∈ A₀) ∧ (l.map Step.vec).sum = g := by
  obtain ⟨A₀, C₀, -, h2, h3⟩ := exists_stepConnector exampleWeights ∅ (by simp)
  exact ⟨A₀, C₀, h2, h3⟩

/-- The residue of the east step is `1 mod 5`. -/
theorem exampleWeights_residue_east :
    stepResidue exampleWeights ⟨Step.vec .east, mem_lattice_of_mem (east_mem_stepSupport _)⟩ =
      (1 : ZMod (stepPeriod exampleWeights)) := by
  have h := stepResidue_of_walk exampleWeights
    (sumWalk_single (v := Step.vec) (east_mem_stepSupport exampleWeights))
  simpa using h

end BipolarBusemann.Internal.LocalLimit.ConnectorExample

end

end
