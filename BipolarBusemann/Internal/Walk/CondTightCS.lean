module

public import BipolarBusemann.Internal.Walk.ComparisonLinear
public import BipolarBusemann.Infrastructure.Walk.Cond.TightMarkov
public import BipolarBusemann.Internal.Walk.ComparisonMoment
public import BipolarBusemann.Internal.Walk.DonskerC
public import BipolarBusemann.Infrastructure.Walk.Donsker.TightWalk

/-!
# Oscillation of the conditioned polygonal path from high levels (packet IP4)

* `Phat_toReal_le`: Cauchy–Schwarz (in AM–GM form) comparison of `P̂ₓ(A)` with the free law
  `P(A)` for events `A` of the first `N` steps, with the second moment of the density
  `densR` bounded by `((x+1)² + N σ_L²)/(c² (x+1)²)`;
* `exists_delta_osc_Phat`: for levels `x ≥ a √n`, the probability under `P̂ₓ` that the polygonal path
  of `n`-rescaled steps oscillates by more than `ε` at scale `δ` on `[0, N]` is `≤ η`, with `δ`
  independent of `n` and `x`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.Donsker BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.Cond BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

theorem measurableSet_of_depsBelow {N : ℕ} {A : Set (ℕ → Step)} (h : DepsBelow N A) :
    MeasurableSet A := by
  have : Nonempty Step := ⟨Step.east⟩
  have : A = ⋃ w : {w : Fin N → Step // extWord w ∈ A}, cylW (w.1 : Fin N → Step) := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · intro hω
      refine ⟨⟨fun i => ω i, ?_⟩, fun i => rfl⟩
      exact (h ω _ fun i hi => by simp [extWord, hi]).1 hω
    · rintro ⟨⟨w, hw⟩, hωw⟩
      exact (h _ ω fun i hi => by simpa [extWord, hi] using (hωw ⟨i, hi⟩).symm).1 hw
  rw [this]
  exact MeasurableSet.iUnion fun w => measurableSet_cylW _

theorem densR_le (x N : ℕ) (ζ : ℕ → Step) :
    densR W.nu Lstep x N ζ ≤
      ((x : ℝ) + 1 + ((Lsum Lstep N ζ : ℤ) : ℝ)) / (renewalConst (W.nu.map Lstep) * ((x : ℝ) + 1)) ∨
      densR W.nu Lstep x N ζ = 0 := by
  unfold densR
  split_ifs with h
  · left
    have hN := h N le_rfl
    set m := ((x : ℤ) + Lsum Lstep N ζ).toNat with hm
    have hmc : (m : ℝ) = (x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ) := by
      have : (m : ℤ) = (x : ℤ) + Lsum Lstep N ζ := Int.toNat_of_nonneg hN
      exact_mod_cast this
    have hc := renewalConst_pos (p := W.nu.map Lstep)
    have h1 := renewalU_le (p := W.nu.map Lstep) m
    have h2 := renewalConst_mul_add_one_le (p := W.nu.map Lstep) x
    have hpos : 0 < renewalConst (W.nu.map Lstep) * ((x : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ (lt_of_lt_of_le hpos h2) hpos]
    rw [hmc] at h1
    have hnum : 0 ≤ (x : ℝ) + 1 + ((Lsum Lstep N ζ : ℤ) : ℝ) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    calc renewalU (W.nu.map Lstep) m * (renewalConst (W.nu.map Lstep) * ((x : ℝ) + 1))
        ≤ ((x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ) + 1) *
          (renewalConst (W.nu.map Lstep) * ((x : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left h2 hnum
          linarith
  · right; rfl

theorem integral_sq_densR_le (x N : ℕ) :
    ∫ ζ, densR W.nu Lstep x N ζ ^ 2 ∂W.lawN ≤
      (((x : ℝ) + 1) ^ 2 + N * W.sigmaL ^ 2) /
        (renewalConst (W.nu.map Lstep) ^ 2 * ((x : ℝ) + 1) ^ 2) := by
  have hc := renewalConst_pos (p := W.nu.map Lstep)
  set c := renewalConst (W.nu.map Lstep)
  have hx : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hint := (integrable_sq_shift_Lsum W ((x : ℝ) + 1) N).div_const (c ^ 2 * ((x : ℝ) + 1) ^ 2)
  have hmeas : Measurable fun ζ => densR W.nu Lstep x N ζ ^ 2 :=
    (measurable_densR x N).pow_const 2
  have hle : ∫ ζ, densR W.nu Lstep x N ζ ^ 2 ∂W.lawN ≤
      ∫ ζ, ((x : ℝ) + 1 + ((Lsum Lstep N ζ : ℤ) : ℝ)) ^ 2 / (c ^ 2 * ((x : ℝ) + 1) ^ 2) ∂W.lawN := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ => sq_nonneg _) hint
      (Filter.Eventually.of_forall fun ζ => ?_)
    rcases densR_le W x N ζ with h | h
    · have h0 := densR_nonneg (q := W.nu) (lstep := Lstep) x N ζ
      calc densR W.nu Lstep x N ζ ^ 2 ≤ (((x : ℝ) + 1 + ((Lsum Lstep N ζ : ℤ) : ℝ)) /
            (c * ((x : ℝ) + 1))) ^ 2 := pow_le_pow_left₀ h0 h 2
        _ = _ := by rw [div_pow, mul_pow]
    · show densR W.nu Lstep x N ζ ^ 2 ≤ _
      rw [h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  refine hle.trans (le_of_eq ?_)
  rw [integral_div, integral_sq_shift_Lsum W]

/-- **Cauchy–Schwarz comparison of `P̂ₓ` and the free law** (in AM–GM form): for an event `A` of the
first `N` steps and any `t > 0`,
`P̂ₓ(A) ≤ P(A)/(2t) + (t/2) · ((x+1)² + N σ_L²) / (c² (x+1)²)`. -/
theorem Phat_toReal_le (x N : ℕ) {A : Set (ℕ → Step)} (hdep : DepsBelow N A) {t : ℝ} (ht : 0 < t) :
    (Phat W.nu Lstep x A).toReal ≤ (W.lawN A).toReal / (2 * t) +
      t * ((((x : ℝ) + 1) ^ 2 + N * W.sigmaL ^ 2) /
        (renewalConst (W.nu.map Lstep) ^ 2 * ((x : ℝ) + 1) ^ 2)) / 2 := by
  have hA := measurableSet_of_depsBelow hdep
  set H : (ℕ → Step) → ℝ := A.indicator (fun _ => (1 : ℝ)) with hH
  have hH0 : ∀ ω, 0 ≤ H ω := fun ω => by by_cases h : ω ∈ A <;> simp [hH, h]
  have hHm : Measurable H := measurable_const.indicator hA
  have hHdep : DepFun N (fun ω => ENNReal.ofReal (H ω)) := by
    intro ω ω' h
    have := hdep ω ω' h
    by_cases h1 : ω ∈ A
    · simp [hH, h1, this.1 h1]
    · have : ω' ∉ A := fun h2 => h1 (this.2 h2)
      simp [hH, h1, this]
  have e1 : (Phat W.nu Lstep x A).toReal = ∫ ω, H ω ∂(Phat W.nu Lstep x) := by
    rw [hH, integral_indicator_const _ hA]; simp [Measure.real]
  have e2 := integral_Phat_eq_integral_mul_densR (q := W.nu) (lstep := Lstep) x N hH0 hHm hHdep
  have e3 : (W.lawN A).toReal = ∫ ω, H ω ∂W.lawN := by
    rw [hH, integral_indicator_const _ hA]; simp [Measure.real]
  have hd2 : Integrable (fun ζ => densR W.nu Lstep x N ζ ^ 2) W.lawN := by
    refine ((integrable_sq_shift_Lsum W ((x : ℝ) + 1) N).div_const
      (renewalConst (W.nu.map Lstep) ^ 2 * ((x : ℝ) + 1) ^ 2)).mono'
      ((measurable_densR x N).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => ?_)
    have hc := renewalConst_pos (p := W.nu.map Lstep)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases densR_le W x N ζ with h | h
    · have h0 := densR_nonneg (q := W.nu) (lstep := Lstep) x N ζ
      calc densR W.nu Lstep x N ζ ^ 2 ≤ (((x : ℝ) + 1 + ((Lsum Lstep N ζ : ℤ) : ℝ)) /
            (renewalConst (W.nu.map Lstep) * ((x : ℝ) + 1))) ^ 2 := pow_le_pow_left₀ h0 h 2
        _ = _ := by rw [div_pow, mul_pow]
    · rw [h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  have hHi : Integrable H W.lawN := (integrable_const (1 : ℝ)).indicator hA
  have hpt : ∀ ω, H ω * densR W.nu Lstep x N ω ≤
      H ω / (2 * t) + t / 2 * densR W.nu Lstep x N ω ^ 2 := by
    intro ω
    have h0 := densR_nonneg (q := W.nu) (lstep := Lstep) x N ω
    by_cases h : ω ∈ A
    · have h1 : H ω = 1 := by simp [hH, h]
      rw [h1]
      have : 0 ≤ (1 - t * densR W.nu Lstep x N ω) ^ 2 / (2 * t) := by positivity
      have e : (1 - t * densR W.nu Lstep x N ω) ^ 2 / (2 * t) =
          1 / (2 * t) + t / 2 * densR W.nu Lstep x N ω ^ 2 - densR W.nu Lstep x N ω := by
        field_simp; ring
      linarith
    · have h1 : H ω = 0 := by simp [hH, h]
      rw [h1]; simp only [zero_mul, zero_div, zero_add]; positivity
  have hRHS : Integrable (fun ω => H ω / (2 * t) + t / 2 * densR W.nu Lstep x N ω ^ 2) W.lawN :=
    (hHi.div_const _).add (hd2.const_mul _)
  have hint1 : Integrable (fun ω => H ω * densR W.nu Lstep x N ω) W.lawN := by
    refine hRHS.mono' (hHm.mul (measurable_densR x N)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hH0 ω) (densR_nonneg x N ω))]
    exact hpt ω
  have hmain : ∫ ω, H ω * densR W.nu Lstep x N ω ∂W.lawN ≤
      ∫ ω, (H ω / (2 * t) + t / 2 * densR W.nu Lstep x N ω ^ 2) ∂W.lawN :=
    integral_mono hint1 hRHS hpt
  rw [e1, e2]
  refine hmain.trans ?_
  rw [integral_add (hHi.div_const _) (hd2.const_mul _), integral_div, integral_const_mul, ← e3]
  have := integral_sq_densR_le W x N
  nlinarith

theorem polyWalk_eq_of_agree {n N : ℕ} {ζ ζ' : ℕ → Step} (h : ∀ i < n * N, ζ i = ζ' i) {t : ℝ≥0}
    (ht : t ≤ N) :
    polyWalk (normStepX W) (normStepY W) n ζ t = polyWalk (normStepX W) (normStepY W) n ζ' t := by
  have hn : (n : ℝ) * (t : ℝ) ≤ ((n * N : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (Nat.cast_nonneg n)
  rw [polyWalk_apply, polyWalk_apply, Prod.mk.injEq]
  constructor
  · rw [polyFun_eq_sum hn, polyFun_eq_sum hn]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [normStepX, h i (Finset.mem_range.1 hi)]
  · rw [polyFun_eq_sum hn, polyFun_eq_sum hn]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [normStepY, h i (Finset.mem_range.1 hi)]

theorem depsBelow_polyOsc (n N : ℕ) (δ ε : ℝ) :
    DepsBelow (n * N) (polyOsc (normStepX W) (normStepY W) n N δ ε) := by
  intro ζ ζ' h
  have key : ∀ {ζ ζ' : ℕ → Step}, (∀ i < n * N, ζ i = ζ' i) →
      ζ ∈ polyOsc (normStepX W) (normStepY W) n N δ ε →
      ζ' ∈ polyOsc (normStepX W) (normStepY W) n N δ ε := by
    rintro ζ ζ' h ⟨s, t, hs, ht, hd, hlt⟩
    refine ⟨s, t, hs, ht, hd, ?_⟩
    rwa [← polyWalk_eq_of_agree W h hs, ← polyWalk_eq_of_agree W h ht]
  exact ⟨key h, key fun i hi => (h i hi).symm⟩

/-- **Oscillation of the conditioned polygon from levels `≥ a √n`.** -/
theorem exists_delta_osc_Phat {a : ℝ} (ha : 0 < a) (N : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n x : ℕ), a * √(n : ℝ) ≤ x →
      Phat W.nu Lstep x (polyOsc (normStepX W) (normStepY W) n N δ ε) ≤ ENNReal.ofReal η := by
  have hc := renewalConst_pos (p := W.nu.map Lstep)
  set c := renewalConst (W.nu.map Lstep)
  have hσ := sigmaL_pos W
  set M0 : ℝ := (1 / c ^ 2) * (1 + N * W.sigmaL ^ 2 / a ^ 2) with hM0
  have hM0pos : 0 < M0 := by positivity
  obtain ⟨δ, hδ, hfree⟩ := exists_delta_polyOsc_all (P := W.lawN) (X := normStepX W)
    (Y := normStepY W) (measurable_normStepX W) (measurable_normStepY W) (iIndepFun_normStepXY W)
    (identDistrib_normStepXY W) (integral_normStepX W) (integral_normStepY W)
    (memLp_normStepX W) (memLp_normStepY W) N hε (η := η ^ 2 / M0) (by positivity)
  refine ⟨δ, hδ, fun n x hx => ?_⟩
  set A := polyOsc (normStepX W) (normStepY W) n N δ ε with hA
  have hdep := depsBelow_polyOsc W n N δ ε
  have ht : 0 < η / M0 := by positivity
  have hcs := Phat_toReal_le W x (n * N) hdep ht
  have hxa : a ^ 2 * n ≤ ((x : ℝ) + 1) ^ 2 := by
    have h1 : a * √(n : ℝ) ≤ (x : ℝ) + 1 := by linarith
    have h2 : 0 ≤ a * √(n : ℝ) := by positivity
    have := pow_le_pow_left₀ h2 h1 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at this
  have hB : (((x : ℝ) + 1) ^ 2 + ((n * N : ℕ) : ℝ) * W.sigmaL ^ 2) / (c ^ 2 * ((x : ℝ) + 1) ^ 2) ≤ M0 := by
    have hx1 : (0 : ℝ) < ((x : ℝ) + 1) ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity), hM0]
    have : ((n * N : ℕ) : ℝ) * W.sigmaL ^ 2 * a ^ 2 ≤ N * W.sigmaL ^ 2 * ((x : ℝ) + 1) ^ 2 := by
      push_cast
      have := mul_le_mul_of_nonneg_left hxa (by positivity : 0 ≤ (N : ℝ) * W.sigmaL ^ 2)
      nlinarith
    have e : (1 / c ^ 2) * (1 + N * W.sigmaL ^ 2 / a ^ 2) * (c ^ 2 * ((x : ℝ) + 1) ^ 2) =
        ((x : ℝ) + 1) ^ 2 + N * W.sigmaL ^ 2 * ((x : ℝ) + 1) ^ 2 / a ^ 2 := by
      field_simp
    rw [e]
    have : ((n * N : ℕ) : ℝ) * W.sigmaL ^ 2 ≤ N * W.sigmaL ^ 2 * ((x : ℝ) + 1) ^ 2 / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact this
    linarith
  have hfr : (W.lawN A).toReal ≤ η ^ 2 / M0 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hfree n)
  have : (Phat W.nu Lstep x A).toReal ≤ η := by
    refine hcs.trans ?_
    have h1 : (W.lawN A).toReal / (2 * (η / M0)) ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc (W.lawN A).toReal ≤ η ^ 2 / M0 := hfr
        _ = η / 2 * (2 * (η / M0)) := by field_simp
    have h2 : η / M0 * (((((x : ℝ) + 1) ^ 2 + ((n * N : ℕ) : ℝ) * W.sigmaL ^ 2) /
        (c ^ 2 * ((x : ℝ) + 1) ^ 2))) / 2 ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_left hB ht.le
      rw [mul_div_assoc'] at this
      have e : η / M0 * M0 = η := by field_simp
      nlinarith
    linarith
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).2 this

end BipolarBusemann.Internal.Walk
