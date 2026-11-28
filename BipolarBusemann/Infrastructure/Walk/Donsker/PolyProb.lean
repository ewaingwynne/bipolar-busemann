module

public import BipolarBusemann.Infrastructure.Walk.Donsker.Poly
public import BipolarBusemann.Infrastructure.Walk.Donsker.Num

/-!
# The polygonal path is uniformly close to the step path

`sup_{t ≤ T} |polyFun ξ n t - walkPath ξ n t| ≤ max_{j ≤ ⌊n T⌋} |ξ j| / √n`, and the maximum of the
first `n T + 1` terms of an i.i.d. square-integrable sequence is `o(√n)` in probability.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {ξ : ℕ → Ω → ℝ}

theorem lintegral_sq_map_ne_top (h2 : MemLp (ξ 0) 2 P) :
    ∫⁻ u, ENNReal.ofReal (u ^ 2) ∂(P.map (ξ 0)) ≠ ∞ := by
  have hint : Integrable (fun ω ↦ ξ 0 ω ^ 2) P := h2.integrable_sq
  rw [lintegral_map' (by fun_prop) h2.aemeasurable]
  exact hint.lintegral_lt_top.ne

/-- The tail of a square-integrable variable at scale `ε √n`, multiplied by the number of terms
`⌊n T⌋ + 1`, tends to `0`. -/
theorem tendsto_card_mul_tail [IsProbabilityMeasure P] (h2 : MemLp (ξ 0) 2 P) {T ε : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * T⌋₊ + 1 : ℕ) : ℝ≥0∞) * P {ω | ε * √(n : ℝ) ≤ |ξ 0 ω|})
      atTop (𝓝 0) := by
  set ν := P.map (ξ 0) with hν
  have hfin := lintegral_sq_map_ne_top h2
  have h1 := tendsto_sq_mul_tail_real ν hfin
  have h0 := tendsto_tail_real ν hfin
  have hy : Tendsto (fun n : ℕ ↦ ε * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  have hlim : Tendsto (fun n : ℕ ↦ T / ε ^ 2 * ((ε * √(n : ℝ)) ^ 2 *
      (ν {u | ε * √(n : ℝ) ≤ |u|}).toReal) + (ν {u | ε * √(n : ℝ) ≤ |u|}).toReal) atTop
      (𝓝 0) := by
    have := ((h1.comp hy).const_mul (T / ε ^ 2)).add (h0.comp hy)
    simpa using this
  have hmeas : ∀ n : ℕ, ν {u | ε * √(n : ℝ) ≤ |u|} = P {ω | ε * √(n : ℝ) ≤ |ξ 0 ω|} := by
    intro n
    rw [hν, Measure.map_apply_of_aemeasurable h2.aemeasurable
      (measurableSet_le measurable_const continuous_abs.measurable)]
    rfl
  have hrw : ∀ n : ℕ, ((⌊(n : ℝ) * T⌋₊ + 1 : ℕ) : ℝ≥0∞) * P {ω | ε * √(n : ℝ) ≤ |ξ 0 ω|} =
      ENNReal.ofReal (((⌊(n : ℝ) * T⌋₊ + 1 : ℕ) : ℝ) *
        (ν {u | ε * √(n : ℝ) ≤ |u|}).toReal) := by
    intro n
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _),
      hmeas, ENNReal.ofReal_natCast]
  simp_rw [hrw]
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal (squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim)
  set g := (ν {u | ε * √(n : ℝ) ≤ |u|}).toReal with hg
  have hg0 : 0 ≤ g := ENNReal.toReal_nonneg
  have hfl : ((⌊(n : ℝ) * T⌋₊ + 1 : ℕ) : ℝ) ≤ T / ε ^ 2 * (ε * √(n : ℝ)) ^ 2 + 1 := by
    push_cast
    have : (⌊(n : ℝ) * T⌋₊ : ℝ) ≤ (n : ℝ) * T := Nat.floor_le (by positivity)
    have e : T / ε ^ 2 * (ε * √(n : ℝ)) ^ 2 = (n : ℝ) * T := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp
    linarith
  calc ((⌊(n : ℝ) * T⌋₊ + 1 : ℕ) : ℝ) * g ≤ (T / ε ^ 2 * (ε * √(n : ℝ)) ^ 2 + 1) * g :=
        mul_le_mul_of_nonneg_right hfl hg0
    _ = _ := by ring

/-- The planar sup-distance between the polygonal and the step path on `[0, T]` is `o(1)` in
probability. -/
theorem tendsto_measure_poly_sub_walk [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t ∈ Set.Icc (0 : ℝ) T,
      ε ≤ dist (polyFun (fun i ↦ X i ω) n t, polyFun (fun i ↦ Y i ω) n t)
        (walkPath X n ω t, walkPath Y n ω t)}) atTop (𝓝 0) := by
  have hXi : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    (hident i).comp (u := fun p : ℝ × ℝ ↦ p.1) measurable_fst
  have hYi : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (hident i).comp (u := fun p : ℝ × ℝ ↦ p.2) measurable_snd
  have hbound : ∀ (Z : ℕ → Ω → ℝ), (∀ i, IdentDistrib (Z i) (Z 0) P P) → MemLp (Z 0) 2 P →
      Tendsto (fun n : ℕ ↦ P {ω | ∃ j ≤ ⌊(n : ℝ) * T⌋₊, ε * √(n : ℝ) ≤ |Z j ω|}) atTop (𝓝 0) := by
    intro Z hZ hZ2
    have hlim := tendsto_card_mul_tail hZ2 hT hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
    have hU : {ω | ∃ j ≤ ⌊(n : ℝ) * T⌋₊, ε * √(n : ℝ) ≤ |Z j ω|} ⊆
        ⋃ j ∈ Finset.range (⌊(n : ℝ) * T⌋₊ + 1), {ω | ε * √(n : ℝ) ≤ |Z j ω|} := by
      rintro ω ⟨j, hj, h⟩
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨j, Nat.lt_succ_of_le hj, h⟩
    refine (measure_mono hU).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have : ∀ j, P {ω | ε * √(n : ℝ) ≤ |Z j ω|} = P {ω | ε * √(n : ℝ) ≤ |Z 0 ω|} := by
      intro j
      have := (hZ j).measure_mem_eq (s := {u : ℝ | ε * √(n : ℝ) ≤ |u|})
        (measurableSet_le measurable_const continuous_abs.measurable)
      exact this
    simp [this, mul_comm]
  have hsub : ∀ n : ℕ, {ω | ∃ t ∈ Set.Icc (0 : ℝ) T,
      ε ≤ dist (polyFun (fun i ↦ X i ω) n t, polyFun (fun i ↦ Y i ω) n t)
        (walkPath X n ω t, walkPath Y n ω t)} ⊆
      {ω | ∃ j ≤ ⌊(n : ℝ) * T⌋₊, ε * √(n : ℝ) ≤ |X j ω|} ∪
        {ω | ∃ j ≤ ⌊(n : ℝ) * T⌋₊, ε * √(n : ℝ) ≤ |Y j ω|} := by
    intro n ω ⟨t, ⟨ht0, htT⟩, hd⟩
    have hj : ⌊(n : ℝ) * t⌋₊ ≤ ⌊(n : ℝ) * T⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left htT (Nat.cast_nonneg _))
    have key : ∀ (Z : ℕ → Ω → ℝ), ε ≤ |polyFun (fun i ↦ Z i ω) n t - walkPath Z n ω t| →
        ∃ j ≤ ⌊(n : ℝ) * T⌋₊, ε * √(n : ℝ) ≤ |Z j ω| := by
      intro Z h
      have h1 := polyFun_sub_walk_le (a := fun i ↦ Z i ω) (n := n) ht0
      have h2 : ε ≤ (√(n : ℝ))⁻¹ * |Z ⌊(n : ℝ) * t⌋₊ ω| := h.trans h1
      refine ⟨_, hj, ?_⟩
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (n : ℝ)) with h0 | hpos
      · rw [← h0] at h2; simp at h2; linarith
      · rw [inv_mul_eq_div, le_div_iff₀ hpos] at h2
        linarith
    rw [Prod.dist_eq, le_max_iff] at hd
    rcases hd with h | h
    · exact Or.inl (key X (by simpa [Real.dist_eq] using h))
    · exact Or.inr (key Y (by simpa [Real.dist_eq] using h))
  have hsum := (hbound X hXi hX2).add (hbound Y hYi hY2)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
  exact (measure_mono (hsub n)).trans (measure_union_le _ _)

end BipolarBusemann.Infrastructure.Walk.Donsker
