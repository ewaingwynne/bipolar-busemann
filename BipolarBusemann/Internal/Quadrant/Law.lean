module

public import Mathlib
public import BipolarBusemann.Internal.Walk.Lemmas
public import BipolarBusemann.Internal.Quadrant.Len

/-!
# Quadrant map: walk conditions holding almost surely under a quadrant law

For `IsQuadrantLaw W 0 μ`: `μ` is a probability measure, and almost surely `L̂(j) ≥ 0` for all `j`
(Definition 3.1: the conditioned walk keeps its first coordinate non-negative).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem isProbabilityMeasure_of_quadrantLaw (W : Weights) {μ : Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have h := hμ []
  have hset : {ζ : ℕ → Step | ∀ i (h : i < ([] : List Step).length), ζ i = ([] : List Step)[i]} =
      Set.univ := by ext ζ; simp
  rw [hset] at h
  have hc : ∀ j ≤ ([] : List Step).length, 0 ≤ ((0 : ℕ) : ℤ) + (partSum [] j).1 := by
    intro j _; simp [partSum]
  rw [h]
  split_ifs
  simp only [List.map_nil, List.prod_nil, one_mul, partSum, List.take_nil, List.sum_nil,
    List.length_nil, Prod.fst_zero, add_zero, Int.toNat_zero, Nat.cast_zero]
  have hU : W.U 0 = ENNReal.ofReal (Infrastructure.Walk.Fluct.renewalU (W.nu.map Walk.Lstep) 0) := by
    have := Walk.U_natCast W 0
    rwa [Nat.cast_zero] at this
  have hpos : W.U 0 ≠ 0 := by
    rw [hU]
    exact (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one
      (Infrastructure.Walk.Fluct.one_le_renewalU _))).ne'
  exact ENNReal.div_self hpos (by rw [hU]; exact ENNReal.ofReal_ne_top)

/-- Almost surely under a quadrant law started at `0`, `L̂(j) ≥ 0` for all `j`. -/
theorem ae_L_nonneg (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ j, 0 ≤ (ZwalkN ζ j).1 := by
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  have hsub : {ζ : ℕ → Step | ¬ 0 ≤ (ZwalkN ζ j).1} ⊆
      ⋃ w ∈ {w : List Step | w.length = j ∧ (partSum w j).1 < 0},
        {ζ : ℕ → Step | ∀ i (h : i < w.length), ζ i = w[i]} := by
    intro ζ hζ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨(List.range j).map ζ, ⟨by simp, ?_⟩, ?_⟩
    · have hζ' : ¬ 0 ≤ (ZwalkN ζ j).1 := hζ
      rw [partSum_range _ _ _ (by simp)]; omega
    · intro i hi; simp
  refine measure_mono_null hsub ((measure_biUnion_null_iff (Set.to_countable _)).mpr ?_)
  rintro w ⟨hw, hneg⟩
  rw [hμ w]
  refine ite_eq_right_iff.mpr (fun hall => ?_)
  exfalso
  have := hall j (by omega)
  simp at this
  omega

end BipolarBusemann.Internal.Quadrant

end
