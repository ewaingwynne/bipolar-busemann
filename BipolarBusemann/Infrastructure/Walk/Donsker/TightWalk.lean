module

public import BipolarBusemann.Infrastructure.Walk.Donsker.TightSet
public import BipolarBusemann.Infrastructure.Walk.Donsker.PolyProb
public import BipolarBusemann.Infrastructure.Walk.Donsker.Planar

/-!
# Tightness of the polygonal random-walk path in `C(ℝ≥0, ℝ × ℝ)`

The IP1b oscillation bound for the step path is transferred to the polygonal path
(`exists_delta_polyOsc_eventually`), extended to *all* `n` by a Lipschitz bound for each fixed `n`
(`exists_delta_polyOsc_all`), and fed to `isTightMeasureSet_of_osc` (`isTightMeasureSet_polyWalk`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {X Y : ℕ → Ω → ℝ}

/-- The event that the polygonal path oscillates by more than `ε` at scale `δ` on `[0, N]`. -/
@[expose] def polyOsc (X Y : ℕ → Ω → ℝ) (n N : ℕ) (δ ε : ℝ) : Set Ω :=
  {ω | ∃ s t : ℝ≥0, s ≤ N ∧ t ≤ N ∧ dist s t ≤ δ ∧
    ε < dist (polyWalk X Y n ω t) (polyWalk X Y n ω s)}

theorem polyOsc_mono {n N : ℕ} {δ δ' ε : ℝ} (h : δ ≤ δ') :
    polyOsc X Y n N δ ε ⊆ polyOsc X Y n N δ' ε := by
  rintro ω ⟨s, t, hs, ht, hd, hlt⟩
  exact ⟨s, t, hs, ht, hd.trans h, hlt⟩

/-- Transfer of the oscillation bound from the step path to the polygonal path, eventually in
`n`. -/
theorem exists_delta_polyOsc_eventually [IsProbabilityMeasure P]
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : P[X 0] = 0) (hY0 : P[Y 0] = 0) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (N : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, P (polyOsc X Y n N δ ε) ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, h1⟩ := planar_exists_delta_oscillation hXm hYm hindep hident hX0 hY0 hX2 hY2
    (T := (N : ℝ)) (Nat.cast_nonneg N) (half_pos hε) (half_pos hη)
  have h2 := tendsto_measure_poly_sub_walk hident hX2 hY2 (T := (N : ℝ)) (Nat.cast_nonneg N)
    (ε := ε / 4) (by positivity)
  have h2' : ∀ᶠ n : ℕ in atTop, P {ω | ∃ t ∈ Set.Icc (0 : ℝ) N, ε / 4 ≤
      dist (polyFun (fun i ↦ X i ω) n t, polyFun (fun i ↦ Y i ω) n t)
        (walkPath X n ω t, walkPath Y n ω t)} < ENNReal.ofReal (η / 2) :=
    (tendsto_order.1 h2).2 _ (ENNReal.ofReal_pos.2 (half_pos hη))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, h2'] with n hn1 hn2
  have hsub : polyOsc X Y n N δ ε ⊆
      {ω | ∃ s ∈ Set.Icc (0 : ℝ) N, ∃ t ∈ Set.Icc (0 : ℝ) N, |s - t| ≤ δ ∧
        ε / 2 < dist (walkPath X n ω t, walkPath Y n ω t) (walkPath X n ω s, walkPath Y n ω s)} ∪
      {ω | ∃ t ∈ Set.Icc (0 : ℝ) N, ε / 4 ≤
        dist (polyFun (fun i ↦ X i ω) n t, polyFun (fun i ↦ Y i ω) n t)
          (walkPath X n ω t, walkPath Y n ω t)} := by
    rintro ω ⟨s, t, hs, ht, hd, hlt⟩
    by_cases hbad : ∃ t ∈ Set.Icc (0 : ℝ) N, ε / 4 ≤
        dist (polyFun (fun i ↦ X i ω) n t, polyFun (fun i ↦ Y i ω) n t)
          (walkPath X n ω t, walkPath Y n ω t)
    · exact Or.inr hbad
    · refine Or.inl ⟨s, ⟨s.2, by exact_mod_cast hs⟩, t, ⟨t.2, by exact_mod_cast ht⟩, ?_, ?_⟩
      · simpa [NNReal.dist_eq, Real.dist_eq] using hd
      · push Not at hbad
        have hs' := hbad s ⟨s.2, by exact_mod_cast hs⟩
        have ht' := hbad t ⟨t.2, by exact_mod_cast ht⟩
        have e : ∀ u : ℝ≥0, polyWalk X Y n ω u =
            (polyFun (fun i ↦ X i ω) n (u : ℝ), polyFun (fun i ↦ Y i ω) n (u : ℝ)) := fun u ↦ rfl
        rw [e, e] at hlt
        have := dist_triangle4 (polyFun (fun i ↦ X i ω) n (t : ℝ), polyFun (fun i ↦ Y i ω) n (t : ℝ))
          (walkPath X n ω t, walkPath Y n ω t) (walkPath X n ω s, walkPath Y n ω s)
          (polyFun (fun i ↦ X i ω) n (s : ℝ), polyFun (fun i ↦ Y i ω) n (s : ℝ))
        rw [dist_comm (walkPath X n ω s, walkPath Y n ω s)] at this
        linarith
  calc P (polyOsc X Y n N δ ε) ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hn1 hn2.le
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]; ring_nf

/-- A real random variable is eventually below integer thresholds with high probability. -/
theorem exists_nat_measure_lt_le [IsFiniteMeasure P] {S : Ω → ℝ} (hS : Measurable S) {η : ℝ}
    (hη : 0 < η) : ∃ k : ℕ, P {ω | (k : ℝ) < S ω} ≤ ENNReal.ofReal η := by
  have hmeas : ∀ k : ℕ, MeasurableSet {ω | (k : ℝ) < S ω} := fun k ↦
    measurableSet_lt measurable_const hS
  have hanti : Antitone fun k : ℕ ↦ {ω | (k : ℝ) < S ω} := fun a b hab ↦
    setOf_subset_setOf.2 fun ω hω ↦ lt_of_le_of_lt (Nat.cast_le.2 hab) hω
  have hlim := tendsto_measure_iInter_atTop (μ := P) (fun k ↦ (hmeas k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have hempty : ⋂ k : ℕ, {ω | (k : ℝ) < S ω} = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨k, hk⟩ := exists_nat_ge (S ω)
    exact ⟨k, hk⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  exact ⟨k, hk.le⟩

/-- Sum of absolute values of the first `M` increments. -/
@[expose] def absSum (X Y : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range M, (|X i ω| + |Y i ω|)

theorem measurable_absSum (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i)) (M : ℕ) :
    Measurable (absSum X Y M) :=
  Finset.measurable_sum _ fun i _ ↦ (continuous_abs.measurable.comp (hXm i)).add (continuous_abs.measurable.comp (hYm i))

theorem absSum_nonneg (M : ℕ) (ω : Ω) : 0 ≤ absSum X Y M ω :=
  Finset.sum_nonneg fun i _ ↦ by positivity

/-- Lipschitz bound of the polygonal path. -/
theorem dist_polyWalk_le (n N : ℕ) (ω : Ω) {s t : ℝ≥0} (hs : s ≤ N) (ht : t ≤ N) :
    dist (polyWalk X Y n ω t) (polyWalk X Y n ω s) ≤
      √(n : ℝ) * absSum X Y (n * N) ω * dist t s := by
  have hn : ∀ u : ℝ≥0, u ≤ N → (n : ℝ) * (u : ℝ) ≤ ((n * N : ℕ) : ℝ) := fun u hu ↦ by
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (Nat.cast_nonneg n)
  have hX := abs_polyFun_sub_le (a := fun i ↦ X i ω) (hn t ht) (hn s hs)
  have hY := abs_polyFun_sub_le (a := fun i ↦ Y i ω) (hn t ht) (hn s hs)
  have hsq : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hts : dist t s = |(t : ℝ) - s| := NNReal.dist_eq t s
  have hX' : ∑ i ∈ Finset.range (n * N), |X i ω| ≤ absSum X Y (n * N) ω :=
    Finset.sum_le_sum fun i _ ↦ by simp [abs_nonneg]
  have hY' : ∑ i ∈ Finset.range (n * N), |Y i ω| ≤ absSum X Y (n * N) ω :=
    Finset.sum_le_sum fun i _ ↦ by simp [abs_nonneg]
  rw [polyWalk_apply, polyWalk_apply, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hts]
  refine max_le ?_ ?_
  · refine hX.trans ?_
    gcongr
  · refine hY.trans ?_
    gcongr

/-- For a fixed `n`, small scales have small oscillation probability. -/
theorem exists_delta_polyOsc_single [IsProbabilityMeasure P]
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i)) (n N : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ P (polyOsc X Y n N δ ε) ≤ ENNReal.ofReal η := by
  obtain ⟨k, hk⟩ := exists_nat_measure_lt_le (P := P) (measurable_absSum hXm hYm (n * N)) hη
  have hpos : 0 < (√(n : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
  refine ⟨ε / ((√(n : ℝ) + 1) * ((k : ℝ) + 1)), by positivity, le_trans (measure_mono ?_) hk⟩
  rintro ω ⟨s, t, hs, ht, hd, hlt⟩
  have h1 := dist_polyWalk_le (X := X) (Y := Y) n N ω hs ht
  have hS := absSum_nonneg (X := X) (Y := Y) (n * N) ω
  have hsq : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  simp only [mem_ofPred_eq]
  by_contra hcon
  push Not at hcon
  set S := absSum X Y (n * N) ω with hSdef
  have h2 : √(n : ℝ) * S * dist t s ≤ √(n : ℝ) * S * (ε / ((√(n : ℝ) + 1) * ((k : ℝ) + 1))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [dist_comm]; exact hd
  have h3 : √(n : ℝ) * S * (ε / ((√(n : ℝ) + 1) * ((k : ℝ) + 1))) ≤
      (√(n : ℝ) + 1) * ((k : ℝ) + 1) * (ε / ((√(n : ℝ) + 1) * ((k : ℝ) + 1))) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  rw [mul_div_cancel₀ _ hpos.ne'] at h3
  linarith

/-- The oscillation bound for the polygonal path, uniform over *all* `n`. -/
theorem exists_delta_polyOsc_all [IsProbabilityMeasure P]
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : P[X 0] = 0) (hY0 : P[Y 0] = 0) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (N : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, P (polyOsc X Y n N δ ε) ≤ ENNReal.ofReal η := by
  obtain ⟨δ0, hδ0, hev⟩ := exists_delta_polyOsc_eventually hXm hYm hindep hident hX0 hY0 hX2 hY2
    N hε hη
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
  have hsingle : ∀ n : ℕ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (polyOsc X Y n N δ ε) ≤ ENNReal.ofReal η := by
    intro n
    obtain ⟨d, hd, hPd⟩ := exists_delta_polyOsc_single (P := P) hXm hYm n N hε hη
    filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
    exact (measure_mono (polyOsc_mono hδ.2.le)).trans hPd
  have hfin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range n0,
      P (polyOsc X Y n N δ ε) ≤ ENNReal.ofReal η :=
    (Filter.eventually_all_finset _).2 fun n _ ↦ hsingle n
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ := (hfin.and ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 δ0 from Ioo_mem_nhdsGT hδ0).and
    self_mem_nhdsWithin)).exists
  refine ⟨δ, hδ3, fun n ↦ ?_⟩
  by_cases hn : n < n0
  · exact hδ1 n (Finset.mem_range.2 hn)
  · exact (measure_mono (polyOsc_mono hδ2.2.le)).trans (hn0 n (not_lt.1 hn))

/-- **Tightness of the polygonal walk in `C(ℝ≥0, ℝ × ℝ)`.** -/
theorem isTightMeasureSet_polyWalk [IsProbabilityMeasure P]
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : P[X 0] = 0) (hY0 : P[Y 0] = 0) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P) :
    IsTightMeasureSet {μ | ∃ n, μ = P.map (polyWalk X Y n)} :=
  isTightMeasureSet_of_osc (fun n ↦ polyWalk X Y n) (fun n ↦ measurable_polyWalk hXm hYm n)
    (fun n ω ↦ polyWalk_zero X Y n ω)
    fun N _ _ hε hη ↦ exists_delta_polyOsc_all hXm hYm hindep hident hX0 hY0 hX2 hY2 N hε hη

end BipolarBusemann.Infrastructure.Walk.Donsker
