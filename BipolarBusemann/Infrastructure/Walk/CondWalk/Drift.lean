/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Facts

/-!
# Drift facts K3, K3' (HT2)

* `integral_lstep_qHat_nonneg` / `integral_lstep_qHat_le` (K3): the drift
  `d(x) = ∫ lstep d(qHat x)` satisfies `0 ≤ d(x) ≤ C_d / U(x)`, `C_d = E[|a|(|a| + 1)]`.
* `PhatSubmartingale` (`integral_cyl_Lsum_succ_ge`): `L̂` is a submartingale, in the elementary form
  `∫_{cyl n u} L_{n+1} dP̂ₓ ≥ ∫_{cyl n u} L_n dP̂ₓ` (cylinders form a π-system of the past).
* The second coordinate: `RStepSigns` (`lstep s = 1 ↔ rstep s = -1`, `lstep s ≤ 0 → rstep s ≥ 0`) gives
  the domination coupling `qHat x {rstep ≥ t} ≤ q {rstep ≥ t}` (K3', `qHat_rstep_ge_le`), and with
  integrability `RStepData` the drift `D(x) = -∫ rstep d(qHat x)` satisfies `0 ≤ D(x) ≤ C_D / U(x)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep : α → ℤ}

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem integrable_lstep : Integrable (fun s => (lstep s : ℝ)) q := by
  have h := SkipFreeStepLaw.integrable_id (p := q.map lstep)
  exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_lstep lstep).aemeasurable).1 h

theorem integrable_lstep_sq : Integrable (fun s => ((lstep s : ℝ)) ^ 2) q := by
  have h := SkipFreeStepLaw.integrable_sq (p := q.map lstep)
  exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_lstep lstep).aemeasurable).1 h

theorem integral_lstep : ∫ s, (lstep s : ℝ) ∂q = 0 := by
  have h := SkipFreeStepLaw.integral_id (p := q.map lstep)
  rwa [integral_map (measurable_lstep lstep).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable] at h

/-- Integrals against `qHat`: `∫ g d(qHat x) = ∫ w_x(lstep s) g(s) dq`. -/
theorem integral_qHat (x : ℕ) (g : α → ℝ) :
    ∫ s, g s ∂(qHat q lstep x) = ∫ s, hWeightR (q.map lstep) x (lstep s) * g s ∂q := by
  have key := integral_withDensity_eq_integral_toReal_smul (μ := q)
    (f := fun s => hWeight (q.map lstep) x (lstep s)) (measurable_of_countable _)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
  unfold qHat
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [hWeight, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hWeightR_nonneg (p := q.map lstep) _ _)]

theorem integrable_qHat (x : ℕ) {g : α → ℝ} (hg : Integrable g q) : Integrable g (qHat q lstep x) := by
  refine Integrable.mono_measure ?_ (qHat_le_three_smul (q := q) (lstep := lstep) x)
  exact hg.smul_measure (by simp)

/-- Weighted integrability: `w_x(lstep s) g(s)` is `q`-integrable when `g` is. -/
theorem integrable_hWeightR_mul (x : ℕ) {g : α → ℝ} (hg : Integrable g q) :
    Integrable (fun s => hWeightR (q.map lstep) x (lstep s) * g s) q := by
  refine (hg.norm.const_mul 3).mono' ?_ ?_
  · exact (measurable_of_countable _).aestronglyMeasurable
  · filter_upwards [ae_lstep_le_one (q := q) (lstep := lstep)] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWeightR_nonneg (p := q.map lstep) _ _),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hWeightR_le_three (p := q.map lstep) x hs) (abs_nonneg _)

/-- **K3.** The drift of `L̂` is non-negative: `d(x) = ∫ lstep d(qHat x) ≥ 0`. -/
theorem integral_lstep_qHat_nonneg (x : ℕ) : 0 ≤ ∫ s, (lstep s : ℝ) ∂(qHat q lstep x) := by
  rw [integral_qHat]
  have h := integral_sub (integrable_hWeightR_mul (q := q) (lstep := lstep) x (integrable_lstep (q := q) (lstep := lstep)))
    (integrable_lstep (q := q) (lstep := lstep))
  have h0 : 0 ≤ ∫ s, (hWeightR (q.map lstep) x (lstep s) * (lstep s : ℝ) - (lstep s : ℝ)) ∂q := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_lstep_le_one (q := q) (lstep := lstep)] with s hs
    have := mul_hWeightR_sub_one_nonneg (q.map lstep) x hs
    simp only [Pi.zero_apply]
    nlinarith
  rw [h, integral_lstep, sub_zero] at h0
  exact h0

/-- `C_d = E[|a|(|a| + 1)]`. -/
def driftConst (q : Measure α) (lstep : α → ℤ) : ℝ := ∫ s, |(lstep s : ℝ)| * (|(lstep s : ℝ)| + 1) ∂q

theorem integrable_driftConst : Integrable (fun s => |(lstep s : ℝ)| * (|(lstep s : ℝ)| + 1)) q := by
  have h := integrable_lstep_sq (q := q) (lstep := lstep)
  have h2 := (integrable_lstep (q := q) (lstep := lstep)).abs
  refine (h.add h2).congr (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  rw [mul_add, mul_one, ← sq, sq_abs]

/-- **K3.** `d(x) ≤ C_d / U(x)`. -/
theorem integral_lstep_qHat_le (x : ℕ) :
    ∫ s, (lstep s : ℝ) ∂(qHat q lstep x) ≤ driftConst q lstep / renewalU (q.map lstep) x := by
  have hUx : 0 < renewalU (q.map lstep) x := lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
  rw [integral_qHat]
  have h := integral_sub (integrable_hWeightR_mul (q := q) (lstep := lstep) x (integrable_lstep (q := q) (lstep := lstep)))
    (integrable_lstep (q := q) (lstep := lstep))
  rw [integral_lstep, sub_zero] at h
  rw [← h, driftConst, ← integral_div]
  refine integral_mono_ae ((integrable_hWeightR_mul x (integrable_lstep (q := q) (lstep := lstep))).sub integrable_lstep)
    (integrable_driftConst.div_const _) ?_
  filter_upwards with s
  have h1 := abs_hWeightR_sub_one_le (q.map lstep) x (lstep s)
  have h2 := renewalU_le (p := q.map lstep) (lstep s).natAbs
  have e : hWeightR (q.map lstep) x (lstep s) * (lstep s : ℝ) - (lstep s : ℝ) =
      (lstep s : ℝ) * (hWeightR (q.map lstep) x (lstep s) - 1) := by ring
  simp only [e]
  calc (lstep s : ℝ) * (hWeightR (q.map lstep) x (lstep s) - 1)
      ≤ |(lstep s : ℝ)| * |hWeightR (q.map lstep) x (lstep s) - 1| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |(lstep s : ℝ)| * (renewalU (q.map lstep) (lstep s).natAbs / renewalU (q.map lstep) x) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |(lstep s : ℝ)| * ((|(lstep s : ℝ)| + 1) / renewalU (q.map lstep) x) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hUx.le) (abs_nonneg _)
        have : (((lstep s).natAbs : ℕ) : ℝ) = |(lstep s : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs]
        linarith
    _ = _ := by ring

end

/-! ### The second coordinate -/

/-- Sign structure of the second coordinate: `lstep s = 1 ↔ rstep s = -1` and
`lstep s ≤ 0 → rstep s ≥ 0`. -/
structure RStepSigns (lstep rstep : α → ℤ) : Prop where
  eq_one_iff : ∀ s, lstep s = 1 ↔ rstep s = -1
  nonneg : ∀ s, lstep s ≤ 0 → 0 ≤ rstep s

/-- `RStepSigns` together with the integrability and centring needed for the drift `D(x)`. -/
structure RStepData (q : Measure α) (lstep rstep : α → ℤ) : Prop extends RStepSigns lstep rstep where
  integrable_rstep : Integrable (fun s => (rstep s : ℝ)) q
  integral_rstep : ∫ s, (rstep s : ℝ) ∂q = 0
  integrable_cD : Integrable (fun s => |(rstep s : ℝ)| * (|(lstep s : ℝ)| + 1)) q

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)] {rstep : α → ℤ}

/-- **K3'.** Domination coupling: `qHat x {rstep ≥ t} ≤ q {rstep ≥ t}` for every integer `t`. -/
theorem qHat_rstep_ge_le (hR : RStepSigns lstep rstep) (x : ℕ) (t : ℤ) :
    qHat q lstep x {s | t ≤ rstep s} ≤ q {s | t ≤ rstep s} := by
  have hnull : qHat q lstep x {s | ¬ lstep s ≤ 1} = 0 := by
    have h := qHat_le_three_smul (q := q) (lstep := lstep) x {s | ¬ lstep s ≤ 1}
    have h0 : q {s | ¬ lstep s ≤ 1} = 0 := ae_iff.1 ae_lstep_le_one
    simp only [Measure.smul_apply, h0, smul_zero, nonpos_iff_eq_zero] at h
    exact h
  rcases le_or_gt t (-1) with ht | ht
  · -- the set has full measure for both
    have hsub : {s | lstep s ≤ 1} ⊆ {s | t ≤ rstep s} := by
      intro s hs
      simp only [Set.mem_ofPred_eq] at hs ⊢
      rcases lt_or_ge (lstep s) 1 with h | h
      · have := hR.nonneg s (by omega); omega
      · have := (hR.eq_one_iff s).1 (by omega); omega
    have h1 : qHat q lstep x {s | t ≤ rstep s} = 1 := by
      have hc : qHat q lstep x {s | t ≤ rstep s}ᶜ = 0 :=
        measure_mono_null (fun s hs => by
          by_contra hh; exact hs (hsub (not_not.1 hh))) hnull
      have := (prob_compl_eq_zero_iff (μ := qHat q lstep x) (s := {s | t ≤ rstep s})
        ((Set.to_countable _).measurableSet)).1 hc
      exact this
    have h2 : q {s | t ≤ rstep s} = 1 := by
      have hc : q {s | t ≤ rstep s}ᶜ = 0 :=
        measure_mono_null (fun s hs => by
          by_contra hh; exact hs (hsub (not_not.1 hh))) (ae_iff.1 ae_lstep_le_one)
      exact (prob_compl_eq_zero_iff ((Set.to_countable _).measurableSet)).1 hc
    rw [h1, h2]
  · -- `t ≥ 0`: only steps with `lstep ≤ 0` contribute, where `w ≤ 1`
    have hsub : ∀ s, lstep s ≤ 1 → t ≤ rstep s → lstep s ≤ 0 := by
      intro s h1 h2
      by_contra hh
      have : lstep s = 1 := by omega
      have := (hR.eq_one_iff s).1 this; omega
    rw [qHat, withDensity_apply _ ((Set.to_countable _).measurableSet)]
    calc ∫⁻ s in {s | t ≤ rstep s}, hWeight (q.map lstep) x (lstep s) ∂q
        ≤ ∫⁻ _ in {s | t ≤ rstep s}, 1 ∂q := by
          refine lintegral_mono_ae ((ae_restrict_iff' (Set.to_countable _).measurableSet).2 ?_)
          filter_upwards [ae_lstep_le_one (q := q) (lstep := lstep)] with s hs hmem
          have := hWeightR_le_one_of_le_zero (p := q.map lstep) x (hsub s hs hmem)
          simpa [hWeight] using ENNReal.ofReal_le_ofReal this
      _ = q {s | t ≤ rstep s} := by simp

/-- `C_D = E[|b|(|a| + 1)]`. -/
def rDriftConst (q : Measure α) (lstep rstep : α → ℤ) : ℝ :=
  ∫ s, |(rstep s : ℝ)| * (|(lstep s : ℝ)| + 1) ∂q

theorem neg_integral_rstep_qHat_eq (hR : RStepData q lstep rstep) (x : ℕ) :
    -∫ s, (rstep s : ℝ) ∂(qHat q lstep x) =
      ∫ s, (rstep s : ℝ) * (1 - hWeightR (q.map lstep) x (lstep s)) ∂q := by
  rw [integral_qHat]
  have h := integral_sub (integrable_hWeightR_mul (q := q) (lstep := lstep) x hR.integrable_rstep)
    hR.integrable_rstep
  rw [hR.integral_rstep, sub_zero] at h
  rw [← h, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.neg_apply]; ring

/-- **K3** (second coordinate). `D(x) = -E^[ΔR̂ | x] ≥ 0`. -/
theorem neg_integral_rstep_qHat_nonneg (hR : RStepData q lstep rstep) (x : ℕ) :
    0 ≤ -∫ s, (rstep s : ℝ) ∂(qHat q lstep x) := by
  rw [neg_integral_rstep_qHat_eq hR]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_lstep_le_one (q := q) (lstep := lstep)] with s hs
  exact mul_one_sub_hWeightR_nonneg (q.map lstep) x hs (hR.eq_one_iff s) (hR.nonneg s)

/-- **K3** (second coordinate). `D(x) ≤ C_D / U(x)`. -/
theorem neg_integral_rstep_qHat_le (hR : RStepData q lstep rstep) (x : ℕ) :
    -∫ s, (rstep s : ℝ) ∂(qHat q lstep x) ≤ rDriftConst q lstep rstep / renewalU (q.map lstep) x := by
  have hUx : 0 < renewalU (q.map lstep) x := lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
  rw [neg_integral_rstep_qHat_eq hR, rDriftConst, ← integral_div]
  refine integral_mono_ae ?_ (hR.integrable_cD.div_const _) ?_
  · have h := integrable_hWeightR_mul (q := q) (lstep := lstep) x hR.integrable_rstep
    refine (hR.integrable_rstep.sub h).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]; ring
  filter_upwards with s
  have h1 := abs_hWeightR_sub_one_le (q.map lstep) x (lstep s)
  have h2 := renewalU_le (p := q.map lstep) (lstep s).natAbs
  calc (rstep s : ℝ) * (1 - hWeightR (q.map lstep) x (lstep s))
      ≤ |(rstep s : ℝ)| * |hWeightR (q.map lstep) x (lstep s) - 1| := by
        rw [← abs_mul]
        calc (rstep s : ℝ) * (1 - hWeightR (q.map lstep) x (lstep s))
            = -((rstep s : ℝ) * (hWeightR (q.map lstep) x (lstep s) - 1)) := by ring
          _ ≤ _ := neg_le_abs _
    _ ≤ |(rstep s : ℝ)| * (renewalU (q.map lstep) (lstep s).natAbs / renewalU (q.map lstep) x) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |(rstep s : ℝ)| * ((|(lstep s : ℝ)| + 1) / renewalU (q.map lstep) x) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hUx.le) (abs_nonneg _)
        have : (((lstep s).natAbs : ℕ) : ℝ) = |(lstep s : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs]
        linarith
    _ = _ := by ring

/-! ### The Markov property of `P̂` one step ahead; `L̂` is a submartingale -/


/-- One more coordinate of a cylinder: the conditional law of step `n` is `qHat` at the current
level. -/
theorem Phat_cyl_inter_coord (x n : ℕ) (u : ℕ → α) (s : α) :
    Phat q lstep x (cyl n u ∩ {ω | ω n = s}) =
      Phat q lstep x (cyl n u) * qHat q lstep ((x : ℤ) + Lsum lstep n u).toNat {s} := by
  have hset : {ω : ℕ → α | ω n = s} = shiftN n ⁻¹' cyl 1 (fun _ => s) := by
    ext ω; simp [cyl, shiftN]
  rw [hset, Phat_cyl_inter_shift x n u (measurableSet_cyl 1 _), Phat_cyl_one]

theorem map_restrict_cyl_eval (x n : ℕ) (u : ℕ → α) :
    ((Phat q lstep x).restrict (cyl n u)).map (fun ω => ω n) =
      Phat q lstep x (cyl n u) • qHat q lstep ((x : ℤ) + Lsum lstep n u).toNat := by
  refine Measure.ext_of_singleton fun s => ?_
  rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _),
    Measure.restrict_apply ((measurable_pi_apply n) (measurableSet_singleton _)), Measure.smul_apply,
    smul_eq_mul]
  have : (fun ω : ℕ → α => ω n) ⁻¹' {s} ∩ cyl n u = cyl n u ∩ {ω | ω n = s} := by
    ext ω; simp [Set.inter_comm]
  rw [this, Phat_cyl_inter_coord]

/-- **K3 (process form).** `L̂` is a submartingale: for every prefix cylinder `A = cyl n u`,
`∫_A L_{n+1} dP̂ₓ ≥ ∫_A L_n dP̂ₓ`. -/
theorem integral_cyl_Lsum_succ_ge (x n : ℕ) (u : ℕ → α) :
    ∫ ω in cyl n u, (Lsum lstep n ω : ℝ) ∂(Phat q lstep x) ≤
      ∫ ω in cyl n u, (Lsum lstep (n + 1) ω : ℝ) ∂(Phat q lstep x) := by
  set y := ((x : ℤ) + Lsum lstep n u).toNat
  have hm : AEMeasurable (fun ω : ℕ → α => ω n) ((Phat q lstep x).restrict (cyl n u)) :=
    (measurable_pi_apply n).aemeasurable
  have hint : Integrable (fun ω : ℕ → α => (lstep (ω n) : ℝ)) ((Phat q lstep x).restrict (cyl n u)) := by
    refine (integrable_map_measure (g := fun s : α => (lstep s : ℝ)) (f := fun ω : ℕ → α => ω n)
      (measurable_of_countable _).aestronglyMeasurable hm).1 ?_
    rw [map_restrict_cyl_eval]
    exact (integrable_qHat y (integrable_lstep (q := q) (lstep := lstep))).smul_measure
      (measure_ne_top _ _)
  have hcongr : ∀ᵐ ω ∂((Phat q lstep x).restrict (cyl n u)),
      (Lsum lstep (n + 1) ω : ℝ) = (Lsum lstep n u : ℝ) + (lstep (ω n) : ℝ) := by
    refine (ae_restrict_iff' (measurableSet_cyl n u)).2 (Filter.Eventually.of_forall fun ω hω => ?_)
    rw [Lsum_succ]
    have : Lsum lstep n ω = Lsum lstep n u := Lsum_congr le_rfl hω
    rw [this]; push_cast; ring
  have hcongr0 : ∀ᵐ ω ∂((Phat q lstep x).restrict (cyl n u)),
      (Lsum lstep n ω : ℝ) = (Lsum lstep n u : ℝ) := by
    refine (ae_restrict_iff' (measurableSet_cyl n u)).2 (Filter.Eventually.of_forall fun ω hω => ?_)
    rw [Lsum_congr le_rfl hω]
  rw [integral_congr_ae hcongr, integral_congr_ae hcongr0,
    integral_add (integrable_const _) hint]
  refine le_add_of_nonneg_right ?_
  have e := integral_map (μ := (Phat q lstep x).restrict (cyl n u)) (φ := fun ω : ℕ → α => ω n)
    (f := fun s : α => (lstep s : ℝ)) hm (measurable_of_countable _).aestronglyMeasurable
  rw [map_restrict_cyl_eval, integral_smul_measure] at e
  rw [← e]
  exact smul_nonneg ENNReal.toReal_nonneg (integral_lstep_qHat_nonneg y)

end

end BipolarBusemann.Infrastructure.Walk.CondWalk
