module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureCutBack
public import BipolarBusemann.Internal.Quadrant.StructureG0

/-!
# Lemma 3.8: the equivalence (packet G1)

For every `n`, almost surely: `λ̂_n^-` is a cut vertex different from all `λ̂_j^-` (`j < n`) iff
`A_n ∩ B_n` occurs.  The forward half is `lemma_3_8_forward` (Proposition 3.3's input); the backward
half is `lemma_3_8_backward`, proved from the geometry of the upper-left and lower-right boundaries.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- **Lemma 3.8, backward half** (deterministic, on `L̂ ≥ 0` and infinitely many times of
`A_n ∩ B_n`): a new cut vertex at `λ̂_n^-`, `n ≥ 1`, forces `A_n ∩ B_n`. -/
theorem lemma_3_8_backward {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) {n : ℕ} (hn : 1 ≤ n)
    (hcut : CutVertex ζ (endId ζ n false)) (hdist : ∀ j < n, endId ζ j false ≠ endId ζ n false) :
    ζ ∈ quadA n ∧ ζ ∈ quadB n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hz := step_east_of_distinct hL hdist
  have hUR := UR_nil_of_cut hinf hz hcut hdist
  exact ⟨quadA_of_UR_nil hUR hz, quadB_of_cut hL hinf hUR hz hcut⟩

/-- **Lemma 3.8, first statement** (deterministic form). -/
theorem lemma_3_8_iff {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) (n : ℕ) :
    (CutVertex ζ (endId ζ n false) ∧ ∀ j < n, endId ζ j false ≠ endId ζ n false) ↔
      (ζ ∈ quadA n ∧ ζ ∈ quadB n) := by
  constructor
  · rintro ⟨hcut, hdist⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ => by
        have : (ZwalkN ζ 0).1 = 0 := by simp [ZwalkN]
        rw [this]; exact hL j⟩
    · exact lemma_3_8_backward hL hinf hn hcut hdist
  · rintro ⟨hA, hB⟩
    exact lemma_3_8_forward hL hA hB

/-- **Lemma 3.8, first statement** (almost surely, for all `n`). -/
theorem ae_lemma_3_8 (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ n : ℕ, (CutVertex ζ (endId ζ n false) ∧ ∀ j < n, endId ζ j false ≠ endId ζ n false) ↔
      (ζ ∈ quadA n ∧ ζ ∈ quadB n) := by
  filter_upwards [ae_L_nonneg W hμ, ae_infinite_AB W hμ] with ζ hL hinf n
  exact lemma_3_8_iff hL hinf n

end BipolarBusemann.Internal.Quadrant

end
