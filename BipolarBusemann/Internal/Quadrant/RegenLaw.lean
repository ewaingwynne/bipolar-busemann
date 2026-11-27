/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Quadrant.RegenCut
public import BipolarBusemann.Infrastructure.Walk.FixedPath

/-!
# Regeneration at the cut times `T_m` (G2, S37.2 `#regeneration`)

Under `P̂₀`, for `C` an event of the first `n` coordinates,
`P̂₀(C ∩ B_n ∩ θ_n⁻¹ E) = P̂₀(C ∩ B_n) · P̂₀(E)` (`Phat_inter_Bset_inter_shift`), hence
`P̂₀({T_m = n} ∩ C ∩ θ_n⁻¹ E) = P̂₀({T_m = n} ∩ C) · P̂₀(E)` (`Phat_cutTime_inter_shift`),
and in particular for a cylinder `C = cyl w` (`Phat_cutTime_inter_cyl_shift`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace BipolarBusemann.Internal.Quadrant.Regen

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep rstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem depsBelow_inter' {n : ℕ} {A B : Set (ℕ → α)} (hA : DepsBelow n A) (hB : DepsBelow n B) :
    DepsBelow n (A ∩ B) := fun ω ω' h => and_congr (hA ω ω' h) (hB ω ω' h)

/-- **Regeneration at `B_n`**: for `C` an event of the first `n` coordinates, the future after `n`
is independent of `C ∩ B_n` and has law `P̂₀`. -/
theorem Phat_inter_Bset_inter_shift (n : ℕ) {C : Set (ℕ → α)} (hC : DepsBelow n C)
    {E : Set (ℕ → α)} (hE : MeasurableSet E) :
    Phat q lstep 0 (C ∩ Bset lstep n ∩ shiftN n ⁻¹' E) =
      Phat q lstep 0 (C ∩ Bset lstep n) * Phat q lstep 0 E := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure q
  have hCm := hC.measurableSet
  have e1 : C ∩ Bset lstep n ∩ shiftN n ⁻¹' E = C ∩ shiftN n ⁻¹' (Fnn lstep ∩ E) := by
    rw [Bset_eq]; ext ω; simp [and_assoc]
  have e2 : C ∩ Bset lstep n = C ∩ shiftN n ⁻¹' (Fnn lstep) := by rw [Bset_eq]
  rw [e1, Phat_inter_shift_of_depsBelow 0 n hCm hC ((measurableSet_Fnn lstep).inter hE)]
  conv_rhs => rw [e2, Phat_inter_shift_of_depsBelow 0 n hCm hC (measurableSet_Fnn lstep)]
  rw [← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  refine setLIntegral_congr_fun hCm fun ω _ => ?_
  rw [Set.inter_comm (Fnn lstep) E, Phat_inter_Fnn _ hE, mul_comm]

/-- **Regeneration at the `m`-th cut time (S37.2 `#regeneration`).** For `n ≥ 1`, `C` an event of
the first `n` coordinates and `E` measurable,
`P̂₀({T_m = n} ∩ C ∩ θ_n⁻¹ E) = P̂₀({T_m = n} ∩ C) · P̂₀(E)`.  (Stated for `T_{m+1}`.) -/
theorem Phat_cutTime_inter_shift (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {C : Set (ℕ → α)}
    (hC : DepsBelow n C) {E : Set (ℕ → α)} (hE : MeasurableSet E) :
    Phat q lstep 0 ({ω | cutTime lstep rstep ω (m + 1) = n} ∩ C ∩ shiftN n ⁻¹' E) =
      Phat q lstep 0 ({ω | cutTime lstep rstep ω (m + 1) = n} ∩ C) * Phat q lstep 0 E := by
  have e : {ω | cutTime lstep rstep ω (m + 1) = n} ∩ C =
      (Etr lstep rstep m n ∩ C) ∩ Bset lstep n := by
    rw [cutTime_succ_eq_Etr_inter m hn]
    ext ω; simp only [Set.mem_inter_iff]; tauto
  rw [e]
  exact Phat_inter_Bset_inter_shift n (depsBelow_inter' (depsBelow_Etr m n) hC) hE

/-- Regeneration at `T_{m+1} = n` with a fixed past word `w` of length `n`:
`P̂₀({T_{m+1} = n} ∩ cyl w ∩ θ_n⁻¹ E) = P̂₀({T_{m+1} = n} ∩ cyl w) · P̂₀(E)`. -/
theorem Phat_cutTime_inter_cyl_shift (m : ℕ) (w : List α) (hw : 1 ≤ w.length)
    {E : Set (ℕ → α)} (hE : MeasurableSet E) :
    Phat q lstep 0 ({ω | cutTime lstep rstep ω (m + 1) = w.length} ∩ fixedCyl w ∩
        shiftN w.length ⁻¹' E) =
      Phat q lstep 0 ({ω | cutTime lstep rstep ω (m + 1) = w.length} ∩ fixedCyl w) *
        Phat q lstep 0 E :=
  Phat_cutTime_inter_shift m hw (depsBelow_fixedCyl w le_rfl) hE

/-- Regeneration at `B_n ∩ cyl w` (no cut-time bookkeeping). -/
theorem Phat_cyl_inter_Bset_inter_shift (w : List α) {E : Set (ℕ → α)} (hE : MeasurableSet E) :
    Phat q lstep 0 (fixedCyl w ∩ Bset lstep w.length ∩ shiftN w.length ⁻¹' E) =
      Phat q lstep 0 (fixedCyl w ∩ Bset lstep w.length) * Phat q lstep 0 E :=
  Phat_inter_Bset_inter_shift w.length (depsBelow_fixedCyl w le_rfl) hE

theorem measurableSet_cutTime_succ_eq [Nonempty α] (m : ℕ) (n : ℕ) :
    MeasurableSet {ω : ℕ → α | cutTime lstep rstep ω (m + 1) = n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {ω : ℕ → α | cutTime lstep rstep ω (m + 1) = 0} =
        (⋃ n : ℕ, {ω | cutTime lstep rstep ω (m + 1) = n + 1})ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro h k hk; omega
      · intro h; by_contra h0; exact h (cutTime lstep rstep ω (m + 1) - 1) (by omega)
    rw [this]
    exact (MeasurableSet.iUnion fun k => by
      rw [cutTime_succ_eq_Etr_inter m (by omega)]
      exact (measurableSet_Etr m _).inter (measurableSet_Bset lstep _)).compl
  · rw [cutTime_succ_eq_Etr_inter m hn]
    exact (measurableSet_Etr m _).inter (measurableSet_Bset lstep _)

end BipolarBusemann.Internal.Quadrant.Regen
