module

public import BipolarBusemann.Infrastructure.Walk.Donsker.BlockMax
public import BipolarBusemann.Infrastructure.Walk.Donsker.Disc
public import BipolarBusemann.Infrastructure.Walk.Donsker.Tail
public import BipolarBusemann.Infrastructure.Walk.Donsker.Num

/-!
# Oscillation of the rescaled random-walk path (packet IP1b)
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {ξ : ℕ → Ω → ℝ}

/-- The rescaled step path `t ↦ n^{-1/2} ∑_{i < ⌊n t⌋} ξ i`. -/
@[expose] noncomputable def walkPath (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * t⌋₊, ξ i ω

/-- The event that the step path has oscillation exceeding `ε` at scale `δ` on `[0, T]`. -/
@[expose] def oscEvent (ξ : ℕ → Ω → ℝ) (n : ℕ) (T δ ε : ℝ) : Set Ω :=
  {ω | ∃ s ∈ Set.Icc (0 : ℝ) T, ∃ t ∈ Set.Icc (0 : ℝ) T, |s - t| ≤ δ ∧
    ε < |walkPath ξ n ω t - walkPath ξ n ω s|}

/-- The block event `E_r`: within the `r`-th block of length `m`, some partial sum exceeds `2 x`. -/
@[expose] def blockEvent (ξ : ℕ → Ω → ℝ) (m : ℕ) (x : ℝ) (r : ℕ) : Set Ω :=
  {ω | ∃ i ≤ m, x + x < |∑ l ∈ Finset.range i, ξ (r * m + l) ω|}

theorem oscEvent_subset {n : ℕ} (hn : 0 < n) {T δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    oscEvent ξ n T δ ε ⊆ ⋃ r ∈ Finset.range (⌊(n : ℝ) * T⌋₊ / ⌈(n : ℝ) * δ⌉₊ + 2),
      blockEvent ξ ⌈(n : ℝ) * δ⌉₊ (ε * √(n : ℝ) / 6) r := by
  intro ω hω
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists, blockEvent, Set.mem_ofPred_eq, Finset.mem_range,
    not_lt, not_le] at hcon
  obtain ⟨s, ⟨hs0, hsT⟩, t, ⟨ht0, htT⟩, hd, hlt⟩ := hω
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnpos
  set R : ℕ → ℝ := fun i ↦ ∑ l ∈ Finset.range i, ξ l ω with hR
  have hbl : ∀ r ≤ ⌊(n : ℝ) * T⌋₊ / ⌈(n : ℝ) * δ⌉₊ + 1, ∀ i ≤ ⌈(n : ℝ) * δ⌉₊,
      |R (r * ⌈(n : ℝ) * δ⌉₊ + i) - R (r * ⌈(n : ℝ) * δ⌉₊)| ≤
        ε * √(n : ℝ) / 6 + ε * √(n : ℝ) / 6 := by
    intro r hr i hi
    simp only [hR, Finset.sum_range_add, add_sub_cancel_left]
    exact le_of_not_gt fun h ↦ hcon r (by omega) i ⟨hi, h⟩
  have key : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → t - s ≤ δ →
      |walkPath ξ n ω t - walkPath ξ n ω s| ≤ ε := by
    intro s t hs hst htT hd
    have h3 := abs_sub_floor_le R hδ hn hbl hs hst htT hd
    have : walkPath ξ n ω t - walkPath ξ n ω s =
        (√(n : ℝ))⁻¹ * (R ⌊(n : ℝ) * t⌋₊ - R ⌊(n : ℝ) * s⌋₊) := by
      simp only [walkPath, hR]; ring
    rw [this, abs_mul, abs_inv, abs_of_pos hsq, inv_mul_le_iff₀ hsq]
    nlinarith
  have hd' := abs_le.1 hd
  rcases le_total s t with hst | hst
  · have := key hs0 hst htT (by linarith [hd'.1])
    exact absurd hlt (not_lt.2 this)
  · have := key ht0 hst hsT (by linarith [hd'.2])
    rw [abs_sub_comm] at this
    exact absurd hlt (not_lt.2 this)

variable [IsProbabilityMeasure P]

theorem measure_oscEvent_le (hm : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h0 : P[ξ 0] = 0) (h2 : MemLp (ξ 0) 2 P)
    {n : ℕ} (hn : 0 < n) {T δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hmv : (⌈(n : ℝ) * δ⌉₊ : ℝ) * Var[ξ 0; P] ≤ (ε * √(n : ℝ) / 6) ^ 2 / 2) :
    P (oscEvent ξ n T δ ε) ≤
      ((⌊(n : ℝ) * T⌋₊ / ⌈(n : ℝ) * δ⌉₊ + 2 : ℕ) : ℝ≥0∞) *
        (2 * P {ω | ε * √(n : ℝ) / 6 < |∑ l ∈ Finset.range ⌈(n : ℝ) * δ⌉₊, ξ l ω|}) := by
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hx : 0 < ε * √(n : ℝ) / 6 := by positivity
  refine (measure_mono (oscEvent_subset hn hδ hε)).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ r ∈ Finset.range (⌊(n : ℝ) * T⌋₊ / ⌈(n : ℝ) * δ⌉₊ + 2),
        P (blockEvent ξ ⌈(n : ℝ) * δ⌉₊ (ε * √(n : ℝ) / 6) r)
      ≤ ∑ r ∈ Finset.range (⌊(n : ℝ) * T⌋₊ / ⌈(n : ℝ) * δ⌉₊ + 2),
          2 * P {ω | ε * √(n : ℝ) / 6 < |∑ l ∈ Finset.range ⌈(n : ℝ) * δ⌉₊, ξ l ω|} :=
        Finset.sum_le_sum fun r _ ↦ block_max_le hm hindep hident h0 h2 _ _ hx hmv
    _ = _ := by simp [mul_comm]

/-- **Oscillation bound (IP1b).**  For every `T ≥ 0`, `ε > 0`, `η > 0` there is `δ > 0` such that
eventually in `n` the probability that the rescaled step path oscillates by more than `ε` at scale
`δ` on `[0, T]` is at most `η`.  Only two moments are used (Ottaviani plus the CLT tail). -/
theorem exists_delta_oscEvent_le (hm : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h0 : P[ξ 0] = 0) (h2 : MemLp (ξ 0) 2 P)
    {T ε η : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, P (oscEvent ξ n T δ ε) ≤ ENNReal.ofReal η := by
  set v : ℝ := Var[ξ 0; P] with hv
  have hv0 : 0 ≤ v := variance_nonneg _ _
  set ν : Measure ℝ := gaussianReal 0 v.toNNReal with hν
  have hνfin := lintegral_sq_gaussianReal_ne_top 0 v.toNNReal
  obtain ⟨δ, hδ, hδ0, hδg⟩ := exists_delta ν hνfin (T := T) hε hη
    (δ0 := ε ^ 2 / (144 * (v + 1))) (by positivity)
  set y : ℝ := ε / (6 * √(2 * δ)) with hy
  have hy0 : 0 < y := by positivity
  set Q : ℝ := (ν {u | y ≤ |u|}).toReal with hQ
  set K : ℝ := T / δ + 2 with hK
  have hK0 : 0 < K := by positivity
  set γ : ℝ≥0∞ := ENNReal.ofReal (η / (8 * K)) with hγ
  have hγ0 : 0 < γ := ENNReal.ofReal_pos.2 (by positivity)
  set mm : ℕ → ℕ := fun n ↦ ⌈(n : ℝ) * δ⌉₊ with hmm
  have hmm_top : Tendsto mm atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp ?_
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hδ
  have hmain : ∀ n : ℕ, ⌈1 / δ⌉₊ + 1 ≤ n → 0 < n ∧ (1 : ℝ) ≤ n * δ := by
    intro n hn
    refine ⟨by omega, ?_⟩
    have h1 : 1 / δ ≤ (n : ℝ) := by
      have := Nat.le_ceil (1 / δ)
      have h2 : (⌈1 / δ⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hceil : ∀ n : ℕ, (1 : ℝ) ≤ n * δ → (⌈(n : ℝ) * δ⌉₊ : ℝ) ≤ 2 * (n * δ) := by
    intro n hn
    have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * δ by positivity)
    linarith
  have hxev : ∀ᶠ n : ℕ in atTop, y * √(mm n : ℝ) ≤ ε * √(n : ℝ) / 6 := by
    filter_upwards [eventually_ge_atTop (⌈1 / δ⌉₊ + 1)] with n hn
    obtain ⟨hn0, hnδ⟩ := hmain n hn
    have hs2 : 0 < √(2 * δ) := Real.sqrt_pos.2 (by positivity)
    have h1 : √(mm n : ℝ) ≤ √(2 * δ) * √(n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have := hceil n hnδ
      simp only [hmm]
      linarith
    rw [hy, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc ε * √(mm n : ℝ) ≤ ε * (√(2 * δ) * √(n : ℝ)) := by gcongr
      _ = ε * √(n : ℝ) / 6 * (6 * √(2 * δ)) := by ring
  have htail := eventually_tail_le (ξ := ξ) hindep hident h0 h2 (y := y) hmm_top
    (x := fun n ↦ ε * √(n : ℝ) / 6) hxev hγ0
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [htail, eventually_ge_atTop (⌈1 / δ⌉₊ + 1)] with n htn hn1
  obtain ⟨hn0, hnδ⟩ := hmain n hn1
  have hmv : (⌈(n : ℝ) * δ⌉₊ : ℝ) * v ≤ (ε * √(n : ℝ) / 6) ^ 2 / 2 := by
    have h1 := hceil n hnδ
    have hsqn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    have h3 : δ * v ≤ ε ^ 2 / 144 := by
      calc δ * v ≤ δ * (v + 1) := by nlinarith
        _ ≤ ε ^ 2 / (144 * (v + 1)) * (v + 1) := by gcongr
        _ = ε ^ 2 / 144 := by field_simp
    calc (⌈(n : ℝ) * δ⌉₊ : ℝ) * v ≤ 2 * (n * δ) * v := by gcongr
      _ = 2 * n * (δ * v) := by ring
      _ ≤ 2 * n * (ε ^ 2 / 144) := by gcongr
      _ = (ε * √(n : ℝ) / 6) ^ 2 / 2 := by rw [div_pow, mul_pow, hsqn]; ring
  refine (measure_oscEvent_le hm hindep hident h0 h2 hn0 hδ hε hmv).trans ?_
  have hk : (((⌊(n : ℝ) * T⌋₊ / ⌈(n : ℝ) * δ⌉₊ + 2 : ℕ)) : ℝ) ≤ K := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hmpos : (0 : ℝ) < ⌈(n : ℝ) * δ⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (by positivity : (0 : ℝ) < n * δ)
    push_cast
    have h1 : ((⌊(n : ℝ) * T⌋₊ / ⌈(n : ℝ) * δ⌉₊ : ℕ) : ℝ) ≤
        (⌊(n : ℝ) * T⌋₊ : ℝ) / ⌈(n : ℝ) * δ⌉₊ := Nat.cast_div_le
    have h2 : (⌊(n : ℝ) * T⌋₊ : ℝ) ≤ n * T := Nat.floor_le (by positivity)
    have h3 : (n : ℝ) * δ ≤ ⌈(n : ℝ) * δ⌉₊ := Nat.le_ceil _
    have h4 : (⌊(n : ℝ) * T⌋₊ : ℝ) / ⌈(n : ℝ) * δ⌉₊ ≤ T / δ := by
      rw [div_le_div_iff₀ hmpos hδ]
      calc (⌊(n : ℝ) * T⌋₊ : ℝ) * δ ≤ n * T * δ := by gcongr
        _ = T * (n * δ) := by ring
        _ ≤ T * ⌈(n : ℝ) * δ⌉₊ := by gcongr
    rw [hK]
    linarith
  have hcast : (((⌊(n : ℝ) * T⌋₊ / ⌈(n : ℝ) * δ⌉₊ + 2 : ℕ)) : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hk
  calc _ ≤ ENNReal.ofReal K * (2 * (ν {u | y ≤ |u|} + γ)) :=
        mul_le_mul' hcast (mul_le_mul' le_rfl htn)
    _ = ENNReal.ofReal (K * (2 * (Q + η / (8 * K)))) := by
        rw [ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add (ENNReal.toReal_nonneg) (by positivity),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
        simp [hγ]
    _ ≤ ENNReal.ofReal η := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : K * (2 * (Q + η / (8 * K))) = 2 * K * Q + η / 4 := by
          field_simp
          ring
        rw [this]
        have hQ0 : 0 ≤ Q := ENNReal.toReal_nonneg
        have : K * 4 * Q ≤ η / 2 := hδg
        linarith

end BipolarBusemann.Infrastructure.Walk.Donsker
