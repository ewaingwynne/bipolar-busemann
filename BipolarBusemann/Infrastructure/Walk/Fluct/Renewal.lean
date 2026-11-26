/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.LadderLaw
public import BipolarBusemann.Infrastructure.Walk.Fluct.RenewalCore

/-!
# The renewal function of the ladder heights (FL8, design F5 (a)-(e))

`renewalU p x = ∑_{k ≥ 0} P[H_k ≤ x]` (`x : ℕ`) is **real valued**; the series has only the terms
`k ≤ x` (`H_k ≥ k`, `renewalU_eq_sum`), so it is finite, and `renewalU p x ≤ x + 1`.

The walk enters only through the renewal recursion `P[H_{k+1} = n] = ∑_j P[H_1 = j] P[H_k = n - j]`
(`ladderProb_succ`, the strong Markov property at the first ladder time) together with the explicit
law of `H_1` (`LadderLaw`); with it `renewalMass p n = ∑_k P[H_k = n]` satisfies the hypotheses
`RenewalData` of the abstract theory `RenewalCore` (`renewalData_ladder`; this is the non-vacuity of
that package), and `renewalU p x = ∑_{n ≤ x} renewalMass p n` (`renewalU_eq_renewalPartial`).

Results (all for `[SkipFreeStepLaw p]`):
* (a) `renewalU_zero`, `renewalU_mono`, `renewalU_le`;
* (b) `renewalU_eq_one_add_sum`, `renewalU_eq_one_add_sum_tail`;
* (c) `renewalU_add_le`, `abs_renewalU_sub_le`;
* (d) `add_one_div_mean_le_renewalU` (`(x+1)/μ ≤ U x`, `μ = σ²/(2ν₁)`);
* (e) `tendsto_renewalU_div_atTop` (`U x / x → 2ν₁/σ²`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

variable {p : Measure ℤ}

/-- `P[H_k = n]`. -/
def ladderProb (p : Measure ℤ) (k n : ℕ) : ℝ := (iidLaw p).real {ω | ladderHeight k ω = n}

theorem ladderLaw_eq_ladderProb (j : ℕ) : ladderLaw p j = ladderProb p 1 j := rfl

theorem ladderProb_nonneg (k n : ℕ) : 0 ≤ ladderProb p k n := measureReal_nonneg

theorem ladderProb_zero_left [IsProbabilityMeasure p] (n : ℕ) :
    ladderProb p 0 n = if n = 0 then 1 else 0 := by
  unfold ladderProb
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    have : {ω : ℕ → ℤ | ladderHeight 0 ω = n} = ∅ := by
      ext ω; simp only [ladderHeight_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [this]; simp

theorem ladderProb_eq_zero [SkipFreeStepLaw p] {k n : ℕ} (h : n < k) : ladderProb p k n = 0 := by
  unfold ladderProb
  rw [measureReal_eq_zero_iff]
  have := ae_ladderHeight_ge (p := p)
  rw [ae_iff] at this
  refine measure_mono_null (fun ω hω => ?_) this
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω ⊢
  exact ⟨k, by rw [hω]; exact_mod_cast h⟩

theorem measure_ladderHeight_le_zero [SkipFreeStepLaw p] {k x : ℕ} (h : x < k) :
    iidLaw p {ω | ladderHeight k ω ≤ x} = 0 := by
  have := ae_ladderHeight_ge (p := p)
  rw [ae_iff] at this
  refine measure_mono_null (fun ω hω => ?_) this
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω ⊢
  have : (x : ℤ) < k := by exact_mod_cast h
  exact ⟨k, by omega⟩


theorem depsBelow_ladderHeight_one_eq (j : ℤ) (m : ℕ) :
    DepsBelow m ({ω : ℕ → ℤ | ladderHeight 1 ω = j} ∩ {ω | negTime ω = m}) := by
  have one : ∀ ω ω' : ℕ → ℤ, (∀ i < m, ω i = ω' i) →
      ω ∈ {ω : ℕ → ℤ | ladderHeight 1 ω = j} ∩ {ω | negTime ω = m} →
      ω' ∈ {ω : ℕ → ℤ | ladderHeight 1 ω = j} ∩ {ω | negTime ω = m} := by
    rintro ω ω' h ⟨h1, h2⟩
    have h3 : negTime ω' = m := (isCoordStoppingTime_negTime m ω ω' h).1 h2
    refine ⟨?_, h3⟩
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    unfold ladderHeight at h1 ⊢
    rw [ladderTime_one] at h1 ⊢
    rw [h2, ENat.toNat_natCast] at h1
    rw [h3, ENat.toNat_natCast, ← walkSum_congr h]
    exact h1
  exact fun ω ω' h => ⟨one ω ω' h, one ω' ω fun i hi => (h i hi).symm⟩

theorem ae_ladderHeight_succ_decomp [SkipFreeStepLaw p] (k : ℕ) :
    ∀ᵐ ω ∂(iidLaw p), ladderHeight (k + 1) ω = ladderHeight 1 ω + ladderHeight k (stopShift negTime ω) ∧
      (k : ℤ) ≤ ladderHeight k (stopShift negTime ω) ∧ 1 ≤ ladderHeight 1 ω := by
  filter_upwards [ae_ladderTime_ne_top (p := p) (k + 1)] with ω hfin
  have hneg : negTime ω ≠ ⊤ := by
    have := ladderTime_ne_top_of_le (show 1 ≤ k + 1 by omega) hfin
    rwa [ladderTime_one] at this
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hneg
  have h1 : ladderTime 1 ω = m := by rw [ladderTime_one, ← hm]
  have e := ladderTime_add_of_eq h1 k
  rw [add_comm 1 k] at e
  have hk : ladderTime k (shiftN m ω) ≠ ⊤ := by
    intro ht; rw [ht] at e; simp at e; exact hfin e
  have hstop : stopShift negTime ω = shiftN m ω := by
    unfold stopShift; rw [← hm, ENat.toNat_natCast]
  rw [hstop]
  refine ⟨?_, le_ladderHeight hk, one_le_ladderHeight_one hneg⟩
  have := ladderHeight_add (j := k) h1 hk
  rw [add_comm 1 k] at this
  exact this


theorem measure_ladderHeight_succ [SkipFreeStepLaw p] (k n : ℕ) :
    iidLaw p {ω | ladderHeight (k + 1) ω = n} =
      ∑ j ∈ Finset.range (n + 1), iidLaw p {ω | ladderHeight 1 ω = j} *
        iidLaw p {ω | ladderHeight k ω = ((n - j : ℕ) : ℤ)} := by
  set A : ℕ → Set (ℕ → ℤ) := fun j => {ω | ladderHeight 1 ω = j} with hA
  set B : ℕ → Set (ℕ → ℤ) := fun j => {ω | ladderHeight k ω = ((n - j : ℕ) : ℤ)} with hB
  have hae : {ω : ℕ → ℤ | ladderHeight (k + 1) ω = n} =ᵐ[iidLaw p]
      ⋃ j ∈ Finset.range (n + 1), (A j ∩ stopShift negTime ⁻¹' B j) := by
    filter_upwards [ae_ladderHeight_succ_decomp (p := p) k] with ω ⟨h1, h2, h3⟩
    apply propext
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, hA, hB,
      Finset.mem_range, exists_prop]
    constructor
    · intro h
      refine ⟨(ladderHeight 1 ω).toNat, by omega, by omega, by omega⟩
    · rintro ⟨j, hj, hj1, hj2⟩
      rw [h1, hj1, hj2]; omega
  have hAm : ∀ j, MeasurableSet (A j) := fun j =>
    measurableSet_eq_fun (measurable_ladderHeight 1) measurable_const
  have hBm : ∀ j, MeasurableSet (B j) := fun j =>
    measurableSet_eq_fun (measurable_ladderHeight k) measurable_const
  rw [measure_congr hae, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact measure_stopShift_preimage p ae_negTime_ne_top
      (fun m => depsBelow_ladderHeight_one_eq (j : ℤ) m) (hBm j)
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    have : (a : ℤ) = b := h1.1.symm.trans h2.1
    exact_mod_cast this
  · exact fun j _ => (hAm j).inter ((measurable_stopShift isCoordStoppingTime_negTime) (hBm j))

theorem ladderProb_succ [SkipFreeStepLaw p] (k n : ℕ) :
    ladderProb p (k + 1) n = ∑ j ∈ Finset.range (n + 1), ladderLaw p j * ladderProb p k (n - j) := by
  unfold ladderProb ladderLaw
  simp only [Measure.real]
  rw [measure_ladderHeight_succ, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_mul]
  · intro j _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)


/-- `u(n) = ∑_k P[H_k = n]`, the renewal mass at `n`. -/
def renewalMass (p : Measure ℤ) (n : ℕ) : ℝ := ∑' k : ℕ, ladderProb p k n

theorem summable_ladderProb [SkipFreeStepLaw p] (n : ℕ) : Summable fun k : ℕ => ladderProb p k n := by
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
  exact ladderProb_eq_zero (by simpa using hk)

theorem renewalMass_nonneg (n : ℕ) : 0 ≤ renewalMass p n :=
  tsum_nonneg fun k => ladderProb_nonneg k n

theorem renewalMass_zero [SkipFreeStepLaw p] : renewalMass p 0 = 1 := by
  unfold renewalMass
  rw [tsum_eq_sum (s := Finset.range 1)]
  · simp [ladderProb_zero_left]
  · intro k hk
    exact ladderProb_eq_zero (by simp at hk; omega)

theorem renewalMass_succ [SkipFreeStepLaw p] {n : ℕ} (hn : 1 ≤ n) :
    renewalMass p n = ∑ ij ∈ Finset.antidiagonal n, ladderLaw p ij.1 * renewalMass p ij.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ladderLaw p i * renewalMass p j) n]
  unfold renewalMass
  rw [(summable_ladderProb n).tsum_eq_zero_add, ladderProb_zero_left, if_neg (by omega), zero_add]
  simp_rw [ladderProb_succ]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left]
  · intro j _
    exact (summable_ladderProb (n - j)).mul_left _

theorem renewalData_ladder [SkipFreeStepLaw p] : RenewalData (ladderLaw p) (renewalMass p) where
  h_nonneg := ladderLaw_nonneg
  h_zero := ladderLaw_zero
  hasSum_h := hasSum_ladderLaw
  summable_mean := hasSum_mul_ladderLaw.summable
  u_nonneg := renewalMass_nonneg
  u_zero := renewalMass_zero
  u_succ := fun _ hn => renewalMass_succ hn


/-- The renewal function `U(x) = ∑_{k ≥ 0} P[H_k ≤ x]` of the ladder heights, real valued.
The series has finitely many nonzero terms (`H_k ≥ k`), see `renewalU_eq_sum`. -/
def renewalU (p : Measure ℤ) (x : ℕ) : ℝ :=
  ∑' k : ℕ, (iidLaw p).real {ω | ladderHeight k ω ≤ x}

theorem real_measure_ladderHeight_le_eq_zero [SkipFreeStepLaw p] {k x : ℕ} (h : x < k) :
    (iidLaw p).real {ω | ladderHeight k ω ≤ x} = 0 := by
  simp [Measure.real, measure_ladderHeight_le_zero h]

theorem summable_real_ladderHeight_le [SkipFreeStepLaw p] (x : ℕ) :
    Summable fun k : ℕ => (iidLaw p).real {ω | ladderHeight k ω ≤ x} := by
  refine summable_of_ne_finset_zero (s := Finset.range (x + 1)) fun k hk => ?_
  exact real_measure_ladderHeight_le_eq_zero (by simpa using hk)

theorem renewalU_eq_sum [SkipFreeStepLaw p] (x : ℕ) :
    renewalU p x = ∑ k ∈ Finset.range (x + 1), (iidLaw p).real {ω | ladderHeight k ω ≤ x} := by
  unfold renewalU
  refine tsum_eq_sum fun k hk => ?_
  exact real_measure_ladderHeight_le_eq_zero (by simpa using hk)

theorem real_ladderHeight_le_eq_sum [SkipFreeStepLaw p] (k x : ℕ) :
    (iidLaw p).real {ω | ladderHeight k ω ≤ x} =
      ∑ n ∈ Finset.range (x + 1), ladderProb p k n := by
  have hae : {ω : ℕ → ℤ | ladderHeight k ω ≤ x} =ᵐ[iidLaw p]
      ⋃ n ∈ Finset.range (x + 1), {ω : ℕ → ℤ | ladderHeight k ω = n} := by
    filter_upwards [ae_ladderHeight_ge (p := p)] with ω h
    apply propext
    have := h k
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro hx; exact ⟨(ladderHeight k ω).toNat, by omega, by omega⟩
    · rintro ⟨n, hn, hn2⟩; omega
  unfold ladderProb
  simp only [Measure.real]
  rw [measure_congr hae, measure_biUnion_finset, ENNReal.toReal_sum]
  · intro n _; exact measure_ne_top _ _
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    have : (a : ℤ) = b := h1.symm.trans h2
    exact_mod_cast this
  · exact fun n _ => measurableSet_eq_fun (measurable_ladderHeight k) measurable_const

theorem renewalU_eq_renewalPartial [SkipFreeStepLaw p] (x : ℕ) :
    renewalU p x = renewalPartial (renewalMass p) x := by
  unfold renewalU renewalPartial renewalMass
  simp_rw [real_ladderHeight_le_eq_sum]
  rw [Summable.tsum_finsetSum]
  intro n _
  exact summable_ladderProb n


section Main

variable [h : SkipFreeStepLaw p]

theorem renewalMean_ladderLaw : renewalMean (ladderLaw p) = stepVar p / (2 * upProb p) :=
  hasSum_mul_ladderLaw.tsum_eq

/-- **F5(a)**: `U(0) = 1`. -/
theorem renewalU_zero : renewalU p 0 = 1 := by
  rw [renewalU_eq_renewalPartial]; exact renewalData_ladder.partialSum_zero

/-- **F5(a)**: `U` is non-decreasing. -/
theorem renewalU_mono : Monotone (renewalU p) := by
  intro x y hxy
  rw [renewalU_eq_renewalPartial, renewalU_eq_renewalPartial]
  exact renewalData_ladder.partialSum_mono hxy

/-- **F5(a)**: `U(x) ≤ x + 1`. -/
theorem renewalU_le (x : ℕ) : renewalU p x ≤ x + 1 := by
  rw [renewalU_eq_renewalPartial]; exact renewalData_ladder.partialSum_le x

theorem one_le_renewalU (x : ℕ) : 1 ≤ renewalU p x := by
  rw [renewalU_eq_renewalPartial]; exact renewalData_ladder.one_le_partialSum x

/-- **F5(b)**: the renewal equation `U(x) = 1 + ∑_{j=1}^x h(j) U(x - j)`, `h(j) = P[H_1 = j]`. -/
theorem renewalU_eq_one_add_sum (x : ℕ) :
    renewalU p x = 1 + ∑ j ∈ Finset.Icc 1 x, ladderLaw p j * renewalU p (x - j) := by
  simp only [renewalU_eq_renewalPartial]
  exact renewalData_ladder.partialSum_eq x

/-- **F5(b)** with the explicit law `h(j) = p{a ≤ -j} / p{1}` of `H_1`. -/
theorem renewalU_eq_one_add_sum_tail (x : ℕ) :
    renewalU p x = 1 + ∑ j ∈ Finset.Icc 1 x,
      p.real (Set.Iic (-(j : ℤ))) / upProb p * renewalU p (x - j) := by
  rw [renewalU_eq_one_add_sum x]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ladderLaw_eq (Finset.mem_Icc.1 hj).1]

/-- **F5(c)**: subadditivity. -/
theorem renewalU_add_le (x y : ℕ) : renewalU p (x + y) ≤ renewalU p x + renewalU p y := by
  simp only [renewalU_eq_renewalPartial]
  exact renewalData_ladder.partialSum_add_le x y

/-- **F5(c)**: `|U(x + a) - U(x)| ≤ U(|a|)` for integers `a` with `x + a ≥ 0`. -/
theorem abs_renewalU_sub_le (x : ℕ) (a : ℤ) (hxa : 0 ≤ (x : ℤ) + a) :
    |renewalU p (x + a).toNat - renewalU p x| ≤ renewalU p a.natAbs := by
  simp only [renewalU_eq_renewalPartial]
  exact renewalData_ladder.abs_partialSum_sub_le x a hxa

/-- **F5(c)**: `|U(x + a) - U(x)| ≤ |a| + 1`. -/
theorem abs_renewalU_sub_le_natAbs_add_one (x : ℕ) (a : ℤ) (hxa : 0 ≤ (x : ℤ) + a) :
    |renewalU p (x + a).toNat - renewalU p x| ≤ a.natAbs + 1 :=
  (abs_renewalU_sub_le x a hxa).trans (renewalU_le _)

/-- **F5(d)**: `(x + 1) / μ ≤ U(x)` with `μ = E H_1 = σ² / (2 ν₁)`. -/
theorem add_one_div_mean_le_renewalU (x : ℕ) :
    ((x : ℝ) + 1) / (stepVar p / (2 * upProb p)) ≤ renewalU p x := by
  have hμ : 0 < stepVar p / (2 * upProb p) := by
    have := SkipFreeStepLaw.stepVar_pos (p := p); have := SkipFreeStepLaw.upProb_pos (p := p)
    positivity
  rw [div_le_iff₀ hμ, mul_comm, ← renewalMean_ladderLaw, renewalU_eq_renewalPartial]
  exact renewalData_ladder.add_one_le_mean_mul x

/-- **F5(e)** (Lemma 3.9): `U(x) / x → 1/μ = 2 ν₁ / σ²`. -/
theorem tendsto_renewalU_div_atTop :
    Filter.Tendsto (fun x : ℕ => renewalU p x / x) Filter.atTop
      (nhds (2 * upProb p / stepVar p)) := by
  have := renewalData_ladder (p := p) |>.tendsto_partialSum_div
  rw [renewalMean_ladderLaw] at this
  have e : 1 / (stepVar p / (2 * upProb p)) = 2 * upProb p / stepVar p := by
    have := SkipFreeStepLaw.stepVar_pos (p := p)
    field_simp
  rw [e] at this
  simpa only [renewalU_eq_renewalPartial] using this

end Main


end BipolarBusemann.Infrastructure.Walk.Fluct
