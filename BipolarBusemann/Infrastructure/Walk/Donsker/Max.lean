module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

/-!
# Ottaviani's maximal inequality
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The independence of the past sum `S_i` (and `S_l`, `l ≤ i`) from the future increment
`∑_{l ∈ [i, m)} Y l`. -/
theorem indep_past_future {Y : ℕ → Ω → ℝ} (hY : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (i : ℕ) (A : Set Ω) (hA : MeasurableSet[⨆ l ∈ (Set.Iio i : Set ℕ),
      MeasurableSpace.comap (Y l) inferInstance] A)
    (B : Set Ω) (hB : MeasurableSet[⨆ l ∈ (Set.Ici i : Set ℕ),
      MeasurableSpace.comap (Y l) inferInstance] B) :
    P (A ∩ B) = P A * P B := by
  have h := indep_iSup_of_disjoint (fun l ↦ (hm l).comap_le) hY.iIndep
    (S := Set.Iio i) (T := Set.Ici i) (by simp [Set.disjoint_left])
  exact (Indep_iff _ _ _).1 h A B hA hB

/-- Partial sums up to index `i` are measurable with respect to the past `σ`-algebra. -/
theorem measurable_past_sum {Y : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (Y i)) {i l : ℕ} (hl : l ≤ i) :
    Measurable[⨆ q ∈ (Set.Iio i : Set ℕ), MeasurableSpace.comap (Y q) inferInstance]
      (fun ω ↦ ∑ q ∈ Finset.range l, Y q ω) := by
  refine Finset.measurable_fun_sum _ fun q hq ↦ ?_
  have hq' : q < i := lt_of_lt_of_le (Finset.mem_range.1 hq) hl
  exact (comap_measurable (Y q)).mono (le_iSup₂ (f := fun q (_ : q ∈ (Set.Iio i : Set ℕ)) ↦
    MeasurableSpace.comap (Y q) inferInstance) q hq') le_rfl

theorem measurable_future_sum {Y : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (Y i)) (i m : ℕ) :
    Measurable[⨆ q ∈ (Set.Ici i : Set ℕ), MeasurableSpace.comap (Y q) inferInstance]
      (fun ω ↦ ∑ q ∈ Finset.Ico i m, Y q ω) := by
  refine Finset.measurable_fun_sum _ fun q hq ↦ ?_
  have hq' : i ≤ q := (Finset.mem_Ico.1 hq).1
  exact (comap_measurable (Y q)).mono (le_iSup₂ (f := fun q (_ : q ∈ (Set.Ici i : Set ℕ)) ↦
    MeasurableSpace.comap (Y q) inferInstance) q hq') le_rfl

/-- **Ottaviani's maximal inequality.** -/
theorem ottaviani [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : iIndepFun Y P)
    (hm : ∀ i, Measurable (Y i)) (m : ℕ) {a b : ℝ} (hab : 0 ≤ a + b) (α : ℝ≥0∞)
    (hα : ∀ i ≤ m, P {ω | b < |∑ l ∈ Finset.Ico i m, Y l ω|} ≤ α) :
    (1 - α) * P {ω | ∃ i ≤ m, a + b < |∑ l ∈ Finset.range i, Y l ω|} ≤
      P {ω | a < |∑ l ∈ Finset.range m, Y l ω|} := by
  classical
  set S : ℕ → Ω → ℝ := fun i ω ↦ ∑ l ∈ Finset.range i, Y l ω with hS
  set T : ℕ → Ω → ℝ := fun i ω ↦ ∑ l ∈ Finset.Ico i m, Y l ω with hT
  set A : ℕ → Set Ω := fun i ↦ {ω | a + b < |S i ω| ∧ ∀ l < i, |S l ω| ≤ a + b} with hA
  have hSm : ∀ i, Measurable (S i) := fun i ↦ Finset.measurable_fun_sum _ fun l _ ↦ hm l
  have hTm : ∀ i, Measurable (T i) := fun i ↦ Finset.measurable_fun_sum _ fun l _ ↦ hm l
  have hAm : ∀ i, MeasurableSet (A i) := by
    intro i
    have : A i = {ω | a + b < |S i ω|} ∩ ⋂ l ∈ Finset.range i, {ω | |S l ω| ≤ a + b} := by
      ext ω; simp [hA]
    rw [this]
    refine (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hSm i))).inter ?_
    exact Finset.measurableSet_biInter _ fun l _ ↦ measurableSet_le (continuous_abs.measurable.comp (hSm l)) measurable_const
  have hAp : ∀ i, MeasurableSet[⨆ q ∈ (Set.Iio i : Set ℕ),
      MeasurableSpace.comap (Y q) inferInstance] (A i) := by
    intro i
    have hS' : ∀ l ≤ i, Measurable[⨆ q ∈ (Set.Iio i : Set ℕ),
        MeasurableSpace.comap (Y q) inferInstance] (fun ω ↦ |S l ω|) :=
      fun l hl ↦ continuous_abs.measurable.comp (measurable_past_sum hm hl)
    have : A i = {ω | a + b < |S i ω|} ∩ ⋂ l ∈ Finset.range i, {ω | |S l ω| ≤ a + b} := by
      ext ω; simp [hA]
    rw [this]
    refine MeasurableSet.inter (measurableSet_lt measurable_const (hS' i le_rfl)) ?_
    exact Finset.measurableSet_biInter _ fun l hl ↦
      measurableSet_le (hS' l (Finset.mem_range.1 hl).le) measurable_const
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1))) A := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun ω hi hj ↦ ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd (hj.2 i h) (not_le.2 hi.1)
    · exact absurd (hi.2 j h) (not_le.2 hj.1)
  have hunion : {ω | ∃ i ≤ m, a + b < |S i ω|} = ⋃ i ∈ Finset.range (m + 1), A i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, hA]
    constructor
    · rintro ⟨i, hi, hlt⟩
      -- take the least such index
      classical
      have hex : ∃ i, i ≤ m ∧ a + b < |S i ω| := ⟨i, hi, hlt⟩
      let j := Nat.find hex
      have hj := Nat.find_spec hex
      refine ⟨j, Nat.lt_succ_of_le hj.1, hj.2, fun l hl ↦ ?_⟩
      by_contra hcon
      exact Nat.find_min hex hl ⟨(hl.le.trans hj.1), not_le.1 hcon⟩
    · rintro ⟨i, hi, hlt, _⟩
      exact ⟨i, Nat.lt_succ_iff.1 hi, hlt⟩
  -- the key inequality for each `i`
  have hkey : ∀ i ∈ Finset.range (m + 1), (1 - α) * P (A i) ≤ P (A i ∩ {ω | |T i ω| ≤ b}) := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hBp : MeasurableSet[⨆ q ∈ (Set.Ici i : Set ℕ),
        MeasurableSpace.comap (Y q) inferInstance] {ω | |T i ω| ≤ b} :=
      measurableSet_le (continuous_abs.measurable.comp (measurable_future_sum hm i m))
        measurable_const
    have hind := indep_past_future hY hm i (A i) (hAp i) _ hBp
    rw [hind, mul_comm]
    refine mul_le_mul_right ?_ _
    have hcompl : P {ω | |T i ω| ≤ b} = 1 - P {ω | b < |T i ω|} := by
      have : {ω | |T i ω| ≤ b} = {ω | b < |T i ω|}ᶜ := by ext ω; simp
      have hms : MeasurableSet {ω | b < |T i ω|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (hTm i))
      rw [this, prob_compl_eq_one_sub hms]
    rw [hcompl]
    exact tsub_le_tsub_left (hα i him) _
  have hsub : ∀ i ∈ Finset.range (m + 1), A i ∩ {ω | |T i ω| ≤ b} ⊆
      A i ∩ {ω | a < |∑ l ∈ Finset.range m, Y l ω|} := by
    intro i hi ω ⟨hAi, hTi⟩
    refine ⟨hAi, ?_⟩
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hsum : ∑ l ∈ Finset.range m, Y l ω = S i ω + T i ω := by
      simp only [hS, hT]
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le i) him]
    have := abs_sub_abs_le_abs_sub (S i ω) (-(T i ω))
    simp only [sub_neg_eq_add, abs_neg] at this
    simp only [Set.mem_ofPred_eq] at hTi ⊢
    rw [hsum]
    have h1 := hAi.1
    linarith
  calc (1 - α) * P {ω | ∃ i ≤ m, a + b < |S i ω|}
      = ∑ i ∈ Finset.range (m + 1), (1 - α) * P (A i) := by
        rw [hunion, measure_biUnion_finset hdisj (fun i _ ↦ hAm i), Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range (m + 1), P (A i ∩ {ω | |T i ω| ≤ b}) := Finset.sum_le_sum hkey
    _ ≤ ∑ i ∈ Finset.range (m + 1), P (A i ∩ {ω | a < |∑ l ∈ Finset.range m, Y l ω|}) :=
        Finset.sum_le_sum fun i hi ↦ measure_mono (hsub i hi)
    _ = P (⋃ i ∈ Finset.range (m + 1), A i ∩ {ω | a < |∑ l ∈ Finset.range m, Y l ω|}) := by
        rw [measure_biUnion_finset]
        · intro i hi j hj hij
          exact (hdisj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
        · intro i _
          exact (hAm i).inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hSm m)))
    _ ≤ P {ω | a < |∑ l ∈ Finset.range m, Y l ω|} := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_iUnion] at hω
        obtain ⟨i, _, _, h⟩ := hω
        exact h

end BipolarBusemann.Infrastructure.Walk.Donsker
