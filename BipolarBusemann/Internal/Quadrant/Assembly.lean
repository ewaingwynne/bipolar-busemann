module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Forward
public import BipolarBusemann.Internal.Quadrant.Law
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Regen
public import BipolarBusemann.Frozen.Anchors.exists_unique_quadrantLaw

/-!
# Proposition 3.3: infinitely many cut vertices of the quadrant map

Assembly: the generic a.s. infinitude of the cut times `n ≥ 1` with `A_n ∩ B_n`
(`ae_infinite_cutTimes`, instantiated with the frozen weights), transported to an arbitrary
quadrant law by uniqueness (`exists_unique_quadrantLaw`), and the forward half of Lemma 3.8.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- Under the quadrant law, almost surely there are infinitely many `n ≥ 1` with `A_n ∩ B_n`. -/
theorem ae_infinite_AB (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite := by
  have hprob := isProbabilityMeasure_of_quadrantLaw W hμ
  have heq : μ = Infrastructure.Walk.CondWalk.Phat W.nu Walk.Lstep 0 :=
    (exists_unique_quadrantLaw W 0).unique ⟨hprob, hμ⟩
      ⟨inferInstance, Walk.isQuadrantLaw_Phat W 0⟩
  rw [heq]
  have := Infrastructure.Walk.CondWalk.Lemma312.ae_infinite_cutTimes
    (Walk.rstepData_nu W) W.η_pos (Walk.integrable_Rstep_moment W)
  filter_upwards [this] with ζ hζ
  simpa only [Infrastructure.Walk.CondWalk.Lemma312.Gs, Set.mem_ofPred_eq, Walk.Aset_Rstep_eq,
    Walk.Bset_Lstep_eq] using hζ

/-- **Proposition 3.3.** -/
theorem prop_3_3 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, {v : ℕ | CutVertex ζ v}.Infinite := by
  filter_upwards [ae_infinite_AB W hμ, ae_L_nonneg W hμ] with ζ hinf hL
  have hinj : Set.InjOn (fun n => endId ζ n false) {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n} := by
    intro n hn n' hn' hnn'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (lemma_3_8_forward hL hn'.2.1 hn'.2.2).2 n hlt hnn'
    · exact (lemma_3_8_forward hL hn.2.1 hn.2.2).2 n' hlt hnn'.symm
  refine (hinf.image hinj).mono ?_
  rintro v ⟨n, hn, rfl⟩
  exact (lemma_3_8_forward hL hn.2.1 hn.2.2).1

end BipolarBusemann.Internal.Quadrant

end
