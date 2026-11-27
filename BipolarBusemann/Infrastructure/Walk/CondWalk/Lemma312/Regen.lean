/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.RegenComb
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Main
public import DirectedDistances.Probability.RenewalCountDichotomy

/-!
# Proposition 3.3, walk side: infinitely many cut times (TB6)

Under `P̂₀`, the set `{n ≥ 1 : A_n ∩ B_n}` of cut times is infinite almost surely
(`ae_infinite_cutTimes`).  The proof is BG25 Lemma 4.9 in the general-`U` form: the event that `n`
is the first cut time is `C_n ∩ B_n` with `C_n` an event of the first `n` coordinates
(`Tfirst_eq`), and conditionally on `B_n` the future is again `P̂₀`
(`Phat_zero_Tfirst_inter_shift`, from the Markov property `Phat_inter_shift_of_depsBelow` and the
regeneration identity `Phat_inter_Fnn`).  Hence `P[N ≥ m + 1] = P[N ≥ m] P[N ≥ 1]` for the number
`N` of cut times, and `DirectedDistances.Probability.ae_infinite_of_geometric_count` together with
Lemma 3.12 (`tsum_Phat_zero_A_inter_B`) gives `N = ∞` a.s.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep rstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem measurableSet_Gs (n : ℕ) : MeasurableSet (Gs lstep rstep n) := by
  by_cases hn : 1 ≤ n
  · have : Gs lstep rstep n = Aset rstep n ∩ Bset lstep n := by
      ext ω; simp [Gs, hn]
    rw [this]; exact (measurableSet_Aset rstep n).inter (measurableSet_Bset lstep n)
  · have : Gs lstep rstep n = ∅ := by ext ω; simp [Gs, hn]
    rw [this]; exact MeasurableSet.empty

theorem measurableSet_Tfirst [Nonempty α] (n : ℕ) : MeasurableSet (Tfirst lstep rstep n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Tfirst_zero]; exact MeasurableSet.empty
  · rw [Tfirst_eq hn]
    exact (depsBelow_Ctrunc n).measurableSet.inter (measurableSet_Bset lstep n)

/-- **Regeneration (BG25 Lemma 4.9, general form).** Conditionally on the first cut time being `n`,
the future after `n` is `P̂₀`. -/
theorem Phat_zero_Tfirst_inter_shift (n : ℕ) {E : Set (ℕ → α)} (hE : MeasurableSet E) :
    Phat q lstep 0 (Tfirst lstep rstep n ∩ shiftN n ⁻¹' E) =
      Phat q lstep 0 (Tfirst lstep rstep n) * Phat q lstep 0 E := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure q
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Tfirst_zero]
  · have hC := (depsBelow_Ctrunc (lstep := lstep) (rstep := rstep) n)
    have hCm := hC.measurableSet
    have e1 : Tfirst lstep rstep n ∩ shiftN n ⁻¹' E =
        Ctrunc lstep rstep n ∩ shiftN n ⁻¹' (Fnn lstep ∩ E) := by
      rw [Tfirst_eq hn, Bset_eq]; ext ω; simp [and_assoc]
    have e2 : Tfirst lstep rstep n = Ctrunc lstep rstep n ∩ shiftN n ⁻¹' (Fnn lstep) := by
      rw [Tfirst_eq hn, Bset_eq]
    rw [e1, Phat_inter_shift_of_depsBelow 0 n hCm hC ((measurableSet_Fnn lstep).inter hE)]
    conv_rhs => rw [e2, Phat_inter_shift_of_depsBelow 0 n hCm hC (measurableSet_Fnn lstep)]
    rw [← lintegral_mul_const' _ _ (measure_ne_top _ _)]
    refine setLIntegral_congr_fun hCm fun ω _ => ?_
    rw [Set.inter_comm (Fnn lstep) E, Phat_inter_Fnn _ hE, mul_comm]

/-- The event `{N ≥ m}` for the number `N` of cut times. -/
def cutCount (lstep rstep : α → ℤ) (m : ℕ) : Set (ℕ → α) :=
  {ω | (m : ℕ∞) ≤ {n | ω ∈ Gs lstep rstep n}.encard}

theorem measurableSet_cutCount (m : ℕ) : MeasurableSet (cutCount lstep rstep m) :=
  DirectedDistances.Probability.measurableSet_le_encard_setOf_mem _ measurableSet_Gs (m : ℕ∞)

theorem cutCount_succ_inter_Tfirst (m n : ℕ) :
    cutCount lstep rstep (m + 1) ∩ Tfirst lstep rstep n =
      Tfirst lstep rstep n ∩ shiftN n ⁻¹' cutCount lstep rstep m := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, cutCount, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [encard_Gs_of_mem_Tfirst h2] at h1
    push_cast at h1
    exact (ENat.add_le_add_iff_right (by simp)).1 h1
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    rw [encard_Gs_of_mem_Tfirst h2]
    push_cast
    exact (ENat.add_le_add_iff_right (by simp)).2 h1

theorem cutCount_one_eq : cutCount lstep rstep 1 = ⋃ n, Tfirst lstep rstep n := by
  ext ω
  simp only [cutCount, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [Nat.cast_one, Set.one_le_encard_iff_nonempty]
  constructor
  · rintro ⟨n, hn⟩
    exact exists_Tfirst ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.1⟩

theorem cutCount_mono {m m' : ℕ} (h : m ≤ m') : cutCount lstep rstep m' ⊆ cutCount lstep rstep m :=
  fun ω hω => by
    simp only [cutCount, Set.mem_ofPred_eq] at hω ⊢
    exact le_trans (by exact_mod_cast h) hω

theorem measure_cutCount_succ (m : ℕ) :
    Phat q lstep 0 (cutCount lstep rstep (m + 1)) =
      Phat q lstep 0 (cutCount lstep rstep m) * Phat q lstep 0 (cutCount lstep rstep 1) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure q
  have hdisj : Pairwise (Function.onFun Disjoint (Tfirst lstep rstep (α := α))) :=
    fun n n' h => Tfirst_disjoint h
  have hsplit : ∀ k : ℕ, 1 ≤ k → Phat q lstep 0 (cutCount lstep rstep k) =
      ∑' n, Phat q lstep 0 (cutCount lstep rstep k ∩ Tfirst lstep rstep n) := by
    intro k hk
    have : cutCount lstep rstep k = ⋃ n, cutCount lstep rstep k ∩ Tfirst lstep rstep n := by
      rw [← Set.inter_iUnion, ← cutCount_one_eq]
      exact (Set.inter_eq_left.2 (cutCount_mono hk)).symm
    conv_lhs => rw [this]
    exact measure_iUnion (fun n n' h => (hdisj h).mono Set.inter_subset_right Set.inter_subset_right)
      (fun n => (measurableSet_cutCount k).inter (measurableSet_Tfirst n))
  rw [hsplit (m + 1) (by omega)]
  have h1 : Phat q lstep 0 (cutCount lstep rstep 1) =
      ∑' n, Phat q lstep 0 (Tfirst lstep rstep n) := by
    rw [cutCount_one_eq]
    exact measure_iUnion hdisj measurableSet_Tfirst
  rw [h1, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [cutCount_succ_inter_Tfirst,
    Phat_zero_Tfirst_inter_shift n (measurableSet_cutCount m), mul_comm]

/-- **TB6 (Proposition 3.3, walk side).** Under `P̂₀`, almost surely there are infinitely many
`n ≥ 1` with `A_n ∩ B_n`. -/
theorem ae_infinite_cutTimes {η : ℝ} (hR : RStepData q lstep rstep) (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) :
    ∀ᵐ ω ∂(Phat q lstep 0), {n | ω ∈ Gs lstep rstep n}.Infinite := by
  refine DirectedDistances.Probability.ae_infinite_of_geometric_count (Phat q lstep 0)
    (Gs lstep rstep) measurableSet_Gs (fun m => ?_) ?_
  · rw [Nat.cast_add, Nat.cast_one]
    exact measure_cutCount_succ m
  · have h := tsum_Phat_zero_A_inter_B hR hη hmom
    rw [tsum_eq_zero_add' CompleteLattice.summable] at h
    have h0 : Phat q lstep 0 (Aset rstep 0 ∩ Bset lstep 0) ≠ ⊤ := measure_ne_top _ _
    have h2 : ∑' n, Phat q lstep 0 (Aset rstep (n + 1) ∩ Bset lstep (n + 1)) = ⊤ := by
      by_contra hne
      exact (ENNReal.add_ne_top.2 ⟨h0, hne⟩) h
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have hG0 : Gs lstep rstep 0 = ∅ := by ext ω; simp [Gs]
    rw [hG0, measure_empty, zero_add]
    rw [← h2]
    refine tsum_congr fun n => ?_
    congr 1
    ext ω; simp [Gs]

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
