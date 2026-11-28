module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Deviation
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Submart

/-!
# Maximal bound for the second coordinate under `P̂₀` (packet IP4, start segment)

With `ξ_j = rstep(ω_j) + D(L̂_j)` the martingale increments of `Lemma312.Increment`, put
`N_j = ∑_{i<j} ξ_i` and `S_m = ∑_{i<m} D(L̂_i) ≥ 0`, so that `R_j = N_j - S_j`.  Doob's maximal
inequality for the submartingale `N²` and the occupation bound `E S_m ≤ C_D · 2 C₀ √m`
(`E[1/U(L̂_i)] = P[T > i]`) give
`P̂₀[max_{j ≤ m} |R_j| ≥ 2λ] ≤ V m/λ² + C √m/λ` (`Phat_zero_Rmax_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep rstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- The martingale `N_j = ∑_{i<j} ξ_i`. -/
def Nproc (q : Measure α) (lstep rstep : α → ℤ) [IsProbabilityMeasure q]
    [SkipFreeStepLaw (q.map lstep)] (j : ℕ) (ω : ℕ → α) : ℝ :=
  ∑ i ∈ Finset.range j, incr q lstep rstep i ω

theorem stronglyMeasurable_Nproc (j : ℕ) :
    StronglyMeasurable[(coordFiltration α) j] (Nproc q lstep rstep j) := by
  unfold Nproc
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
  exact (stronglyMeasurable_incr (q := q) (lstep := lstep) (rstep := rstep) i).mono
    ((coordFiltration α).mono (Finset.mem_range.1 hi))

theorem integrable_incr_sq (hR : RStepData q lstep rstep) {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (j : ℕ) :
    Integrable (fun ω => incr q lstep rstep j ω ^ 2) (Phat q lstep 0) := by
  refine (integrable_eval (integrable_bound_sq hR hη hmom) 0 j).mono'
    ((measurable_incr (q := q) (lstep := lstep) (rstep := rstep) j).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_incr_le hR j ω) 2

theorem memLp_incr (hR : RStepData q lstep rstep) {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (j : ℕ) :
    MemLp (incr q lstep rstep j) 2 (Phat q lstep 0) :=
  (memLp_two_iff_integrable_sq
    (measurable_incr (q := q) (lstep := lstep) (rstep := rstep) j).aestronglyMeasurable).2
    (integrable_incr_sq hR hη hmom j)

theorem memLp_Nproc (hR : RStepData q lstep rstep) {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (j : ℕ) :
    MemLp (Nproc q lstep rstep j) 2 (Phat q lstep 0) := by
  unfold Nproc
  have := memLp_finsetSum (Finset.range j) (p := 2) (μ := Phat q lstep 0)
    (f := fun i => incr q lstep rstep i) (fun i _ => memLp_incr hR hη hmom i)
  convert this using 1

theorem Nproc_succ (j : ℕ) (ω : ℕ → α) :
    Nproc q lstep rstep (j + 1) ω = Nproc q lstep rstep j ω + incr q lstep rstep j ω := by
  simp [Nproc, Finset.sum_range_succ]

/-- Conditional expectation of the square of the martingale. -/
theorem condExp_Nproc_sq (hR : RStepData q lstep rstep) {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (j : ℕ) :
    (Phat q lstep 0)[fun ω => Nproc q lstep rstep (j + 1) ω ^ 2 | (coordFiltration α) j]
      =ᵐ[Phat q lstep 0] fun ω => Nproc q lstep rstep j ω ^ 2 +
        (Phat q lstep 0)[fun ω => incr q lstep rstep j ω ^ 2 | (coordFiltration α) j] ω := by
  set P := Phat q lstep 0
  have hN := memLp_Nproc hR hη hmom j
  have hξ := memLp_incr hR hη hmom j
  have hN2 : Integrable (fun ω => Nproc q lstep rstep j ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hN.aestronglyMeasurable).1 hN
  have hξ2 : Integrable (fun ω => incr q lstep rstep j ω ^ 2) P :=
    integrable_incr_sq hR hη hmom j
  have hNξ : Integrable (fun ω => Nproc q lstep rstep j ω * incr q lstep rstep j ω) P :=
    hN.integrable_mul hξ
  have hξ1 : Integrable (incr q lstep rstep j) P := hξ.integrable one_le_two
  have e : (fun ω => Nproc q lstep rstep (j + 1) ω ^ 2) = fun ω =>
      (Nproc q lstep rstep j ω ^ 2 + 2 * (Nproc q lstep rstep j ω * incr q lstep rstep j ω)) +
        incr q lstep rstep j ω ^ 2 := by
    funext ω; rw [Nproc_succ]; ring
  rw [e]
  have h1 := condExp_add (hN2.add (hNξ.const_mul 2)) hξ2 (coordFiltration α j)
  have h2 := condExp_add hN2 (hNξ.const_mul 2) (coordFiltration α j)
  have h3 : P[fun ω => Nproc q lstep rstep j ω ^ 2 | (coordFiltration α) j] =
      fun ω => Nproc q lstep rstep j ω ^ 2 :=
    condExp_of_stronglyMeasurable ((coordFiltration α).le j)
      ((stronglyMeasurable_Nproc j).pow 2) hN2
  have h4 := condExp_smul (m := coordFiltration α j) (μ := P) (2 : ℝ)
    (fun ω => Nproc q lstep rstep j ω * incr q lstep rstep j ω)
  have h5 := condExp_mul_of_stronglyMeasurable_left (m := coordFiltration α j) (μ := P)
    (stronglyMeasurable_Nproc (q := q) (lstep := lstep) (rstep := rstep) j) hNξ hξ1
  have h6 := condExp_incr hR j
  filter_upwards [h1, h2, h4, h5, h6] with ω a1 a2 a4 a5 a6
  have h3' := congrFun h3 ω
  have b1 : P[fun ω => Nproc q lstep rstep j ω ^ 2 + 2 * (Nproc q lstep rstep j ω *
      incr q lstep rstep j ω) + incr q lstep rstep j ω ^ 2 | coordFiltration α j] ω =
      P[fun ω => Nproc q lstep rstep j ω ^ 2 + 2 * (Nproc q lstep rstep j ω *
        incr q lstep rstep j ω) | coordFiltration α j] ω +
      P[fun ω => incr q lstep rstep j ω ^ 2 | coordFiltration α j] ω := a1
  have b2 : P[fun ω => Nproc q lstep rstep j ω ^ 2 + 2 * (Nproc q lstep rstep j ω *
        incr q lstep rstep j ω) | coordFiltration α j] ω =
      P[fun ω => Nproc q lstep rstep j ω ^ 2 | coordFiltration α j] ω +
      P[fun ω => 2 * (Nproc q lstep rstep j ω * incr q lstep rstep j ω) | coordFiltration α j] ω := a2
  have b4 : P[fun ω => 2 * (Nproc q lstep rstep j ω * incr q lstep rstep j ω) |
      coordFiltration α j] ω =
      2 * P[fun ω => Nproc q lstep rstep j ω * incr q lstep rstep j ω | coordFiltration α j] ω := a4
  have b5 : P[fun ω => Nproc q lstep rstep j ω * incr q lstep rstep j ω | coordFiltration α j] ω =
      Nproc q lstep rstep j ω * P[incr q lstep rstep j | coordFiltration α j] ω := a5
  have b6 : P[incr q lstep rstep j | coordFiltration α j] ω = 0 := a6
  rw [b1, b2, b4, b5, b6, h3']
  ring

theorem submartingale_Nproc_sq (hR : RStepData q lstep rstep) {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) :
    Submartingale (fun j ω => Nproc q lstep rstep j ω ^ 2) (coordFiltration α) (Phat q lstep 0) := by
  refine submartingale_of_condExp_sub_nonneg_nat
    (fun j => (stronglyMeasurable_Nproc j).pow 2) (fun j => ?_) fun j => ?_
  · exact (memLp_two_iff_integrable_sq (memLp_Nproc hR hη hmom j).aestronglyMeasurable).1
      (memLp_Nproc hR hη hmom j)
  · have hint : ∀ i, Integrable (fun ω => Nproc q lstep rstep i ω ^ 2) (Phat q lstep 0) := fun i =>
      (memLp_two_iff_integrable_sq (memLp_Nproc hR hη hmom i).aestronglyMeasurable).1
        (memLp_Nproc hR hη hmom i)
    have h1 := condExp_sub (hint (j + 1)) (hint j) (coordFiltration α j) (μ := Phat q lstep 0)
    have h2 := condExp_Nproc_sq hR hη hmom j
    have h3 : (Phat q lstep 0)[fun ω => Nproc q lstep rstep j ω ^ 2 | (coordFiltration α) j] =
        fun ω => Nproc q lstep rstep j ω ^ 2 :=
      condExp_of_stronglyMeasurable ((coordFiltration α).le j)
        ((stronglyMeasurable_Nproc j).pow 2) (hint j)
    have h4 : 0 ≤ᵐ[Phat q lstep 0] (Phat q lstep 0)[fun ω => incr q lstep rstep j ω ^ 2 |
        (coordFiltration α) j] := condExp_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    filter_upwards [h1, h2, h4] with ω a1 a2 a4
    have h3' := congrFun h3 ω
    have b1 : (Phat q lstep 0)[(fun ω => Nproc q lstep rstep (j + 1) ω ^ 2) -
        (fun ω => Nproc q lstep rstep j ω ^ 2) | coordFiltration α j] ω =
        (Phat q lstep 0)[fun ω => Nproc q lstep rstep (j + 1) ω ^ 2 | coordFiltration α j] ω -
        (Phat q lstep 0)[fun ω => Nproc q lstep rstep j ω ^ 2 | coordFiltration α j] ω := a1
    show 0 ≤ (Phat q lstep 0)[(fun ω => Nproc q lstep rstep (j + 1) ω ^ 2) -
        (fun ω => Nproc q lstep rstep j ω ^ 2) | coordFiltration α j] ω
    rw [b1, a2, h3']
    simp only [Pi.zero_apply] at a4
    linarith

theorem integral_incr_sq_le (hR : RStepData q lstep rstep) {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (j : ℕ) :
    ∫ ω, incr q lstep rstep j ω ^ 2 ∂(Phat q lstep 0) ≤ 3 * ∫ s, bound q lstep rstep s ^ 2 ∂q := by
  have hB := integrable_bound_sq hR hη hmom
  have h1 : ∫ ω, incr q lstep rstep j ω ^ 2 ∂(Phat q lstep 0) ≤
      ∫ ω, bound q lstep rstep (ω j) ^ 2 ∂(Phat q lstep 0) :=
    integral_mono (integrable_incr_sq hR hη hmom j) (integrable_eval hB 0 j) fun ω => by
      simp only
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_incr_le hR j ω) 2
  refine h1.trans ?_
  have e := integral_map (μ := Phat q lstep 0) (φ := fun ω : ℕ → α => ω j)
    (f := fun s => bound q lstep rstep s ^ 2) (measurable_pi_apply j).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable
  rw [← e]
  have h3 := integral_mono_measure (map_eval_le (q := q) (lstep := lstep) 0 j)
    (Filter.Eventually.of_forall fun s => sq_nonneg (bound q lstep rstep s))
    (hB.smul_measure (by simp : (3 : ℝ≥0∞) ≠ ⊤))
  rw [integral_smul_measure] at h3
  simpa using h3

theorem integral_Nproc_sq_le (hR : RStepData q lstep rstep) {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (m : ℕ) :
    ∫ ω, Nproc q lstep rstep m ω ^ 2 ∂(Phat q lstep 0) ≤ (3 * ∫ s, bound q lstep rstep s ^ 2 ∂q) * m := by
  induction m with
  | zero => simp [Nproc]
  | succ m ih =>
    have h := condExp_Nproc_sq hR hη hmom m
    have hint : Integrable (fun ω => Nproc q lstep rstep (m + 1) ω ^ 2) (Phat q lstep 0) :=
      (memLp_two_iff_integrable_sq (memLp_Nproc hR hη hmom (m + 1)).aestronglyMeasurable).1
        (memLp_Nproc hR hη hmom (m + 1))
    have hint0 : Integrable (fun ω => Nproc q lstep rstep m ω ^ 2) (Phat q lstep 0) :=
      (memLp_two_iff_integrable_sq (memLp_Nproc hR hη hmom m).aestronglyMeasurable).1
        (memLp_Nproc hR hη hmom m)
    have hξ := integrable_incr_sq hR hη hmom m
    have e1 : ∫ ω, Nproc q lstep rstep (m + 1) ω ^ 2 ∂(Phat q lstep 0) =
        ∫ ω, (Nproc q lstep rstep m ω ^ 2 +
          (Phat q lstep 0)[fun ω => incr q lstep rstep m ω ^ 2 | (coordFiltration α) m] ω)
          ∂(Phat q lstep 0) := by
      rw [← integral_condExp ((coordFiltration α).le m) (f := fun ω => Nproc q lstep rstep (m + 1) ω ^ 2)]
      exact integral_congr_ae h
    rw [e1, integral_add hint0 integrable_condExp, integral_condExp ((coordFiltration α).le m)]
    have := integral_incr_sq_le hR hη hmom m
    push_cast
    linarith

/-- **Doob's `L²` inequality for `N`.** -/
theorem Phat_zero_Nmax_le (hR : RStepData q lstep rstep) {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (Phat q lstep 0 {ω | ∃ j ≤ m, lam ≤ |Nproc q lstep rstep j ω|}).toReal ≤
      (3 * ∫ s, bound q lstep rstep s ^ 2 ∂q) * m / lam ^ 2 := by
  set P := Phat q lstep 0
  have hnn : (0 : ℕ → (ℕ → α) → ℝ) ≤ fun j ω => Nproc q lstep rstep j ω ^ 2 :=
    fun j ω => sq_nonneg _
  have hl2 : 0 < lam ^ 2 := by positivity
  have h : ENNReal.ofNNReal ⟨lam ^ 2, hl2.le⟩ * P {ω | lam ^ 2 ≤
      (range (m + 1)).sup' nonempty_range_add_one fun k => Nproc q lstep rstep k ω ^ 2} ≤
      ENNReal.ofReal (∫ ω in {ω | lam ^ 2 ≤
      (range (m + 1)).sup' nonempty_range_add_one fun k => Nproc q lstep rstep k ω ^ 2},
        Nproc q lstep rstep m ω ^ 2 ∂P) :=
    maximal_ineq (submartingale_Nproc_sq hR hη hmom) hnn (ε := ⟨lam ^ 2, hl2.le⟩) m
  have hset : {ω : ℕ → α | lam ^ 2 ≤
      (range (m + 1)).sup' nonempty_range_add_one fun k => Nproc q lstep rstep k ω ^ 2} =
      {ω | ∃ j ≤ m, lam ≤ |Nproc q lstep rstep j ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, h1⟩
      exact ⟨j, by omega, by
        have : lam ^ 2 ≤ |Nproc q lstep rstep j ω| ^ 2 := by rwa [sq_abs]
        exact le_of_sq_le_sq (by simpa using this) (abs_nonneg _) |>.trans le_rfl⟩
    · rintro ⟨j, hj, h1⟩
      refine ⟨j, by omega, ?_⟩
      have : lam ^ 2 ≤ |Nproc q lstep rstep j ω| ^ 2 := pow_le_pow_left₀ hlam.le h1 2
      rwa [sq_abs] at this
  rw [hset] at h
  have hint : Integrable (fun ω => Nproc q lstep rstep m ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (memLp_Nproc hR hη hmom m).aestronglyMeasurable).1
      (memLp_Nproc hR hη hmom m)
  have hpos : ∫ ω in {ω | ∃ j ≤ m, lam ≤ |Nproc q lstep rstep j ω|}, Nproc q lstep rstep m ω ^ 2 ∂P ≤
      (3 * ∫ s, bound q lstep rstep s ^ 2 ∂q) * m :=
    (setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω => sq_nonneg _)).trans
      (integral_Nproc_sq_le hR hη hmom m)
  have h2 := h.trans (ENNReal.ofReal_le_ofReal hpos)
  have h3 : ENNReal.ofReal (lam ^ 2) * P {ω | ∃ j ≤ m, lam ≤ |Nproc q lstep rstep j ω|} ≤
      ENNReal.ofReal ((3 * ∫ s, bound q lstep rstep s ^ 2 ∂q) * m) := by
    have e : ENNReal.ofNNReal ⟨lam ^ 2, hl2.le⟩ = ENNReal.ofReal (lam ^ 2) := by
      rw [ENNReal.ofReal]; congr 1; ext; simp [hl2.le]; rfl
    rwa [e] at h2
  have hV : 0 ≤ (3 * ∫ s, bound q lstep rstep s ^ 2 ∂q) * m :=
    mul_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun s => sq_nonneg _)) (Nat.cast_nonneg m)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl2.le, ENNReal.toReal_ofReal hV] at this
  rw [le_div_iff₀ hl2]
  linarith

/-- The cumulative drift `S_m = ∑_{i<m} D(L̂_i)`. -/
def Sproc (q : Measure α) (lstep rstep : α → ℤ) [IsProbabilityMeasure q]
    [SkipFreeStepLaw (q.map lstep)] (m : ℕ) (ω : ℕ → α) : ℝ :=
  ∑ i ∈ Finset.range m, Dstep q lstep rstep (level lstep 0 i ω)

theorem Sproc_nonneg (hR : RStepData q lstep rstep) (m : ℕ) (ω : ℕ → α) :
    0 ≤ Sproc q lstep rstep m ω :=
  Finset.sum_nonneg fun i _ => Dstep_nonneg hR _

theorem Sproc_mono (hR : RStepData q lstep rstep) {j m : ℕ} (h : j ≤ m) (ω : ℕ → α) :
    Sproc q lstep rstep j ω ≤ Sproc q lstep rstep m ω :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
    fun i _ _ => Dstep_nonneg hR _

theorem Lsum_rstep_eq (j : ℕ) (ω : ℕ → α) :
    (Lsum rstep j ω : ℝ) = Nproc q lstep rstep j ω - Sproc q lstep rstep j ω := by
  unfold Nproc Sproc incr
  rw [Finset.sum_add_distrib]
  simp [Lsum]

theorem integral_Sproc_le (hR : RStepData q lstep rstep) (m : ℕ) :
    ∫ ω, Sproc q lstep rstep m ω ∂(Phat q lstep 0) ≤
      rDriftConst q lstep rstep * (2 * persistConst (q.map lstep) * √m) := by
  have hint : ∀ i, Integrable (fun ω => Dstep q lstep rstep (level lstep 0 i ω)) (Phat q lstep 0) := by
    intro i
    refine Integrable.of_bound (C := rDriftConst q lstep rstep) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((stronglyMeasurable_level_comp (lstep := lstep) (α := α) 0 i
        (Dstep q lstep rstep)).mono ((coordFiltration α).le i)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Dstep_nonneg hR _)]; exact Dstep_le hR _
  have hinv : ∀ i, Integrable (fun ω => 1 / renewalU (q.map lstep) (level lstep 0 i ω)) (Phat q lstep 0) := by
    intro i
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((stronglyMeasurable_level_comp (lstep := lstep) (α := α) 0 i
        (fun l => 1 / renewalU (q.map lstep) l)).mono ((coordFiltration α).le i)).aestronglyMeasurable
    · have := one_le_renewalU (p := q.map lstep) (level lstep 0 i ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_one (by linarith)).2 this
  unfold Sproc
  rw [integral_finsetSum _ fun i _ => hint i]
  calc ∑ i ∈ Finset.range m, ∫ ω, Dstep q lstep rstep (level lstep 0 i ω) ∂(Phat q lstep 0)
      ≤ ∑ i ∈ Finset.range m, rDriftConst q lstep rstep * persistProb (q.map lstep) i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← integral_inv_level i, ← integral_const_mul]
        refine integral_mono (hint i) ((hinv i).const_mul _) fun ω => ?_
        have := neg_integral_rstep_qHat_le hR (level lstep 0 i ω)
        simpa [Dstep, div_eq_mul_inv] using this
    _ = rDriftConst q lstep rstep * ∑ i ∈ Finset.range m, persistProb (q.map lstep) i := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_persistProb_le m)
        (rDriftConst_nonneg (q := q) (lstep := lstep) (rstep := rstep))

/-- **Maximal bound for the second coordinate.** `P̂₀[max_{j ≤ m} |R_j| ≥ 2λ] ≤ V m/λ² + C √m/λ`. -/
theorem Phat_zero_Rmax_le (hR : RStepData q lstep rstep) {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (Phat q lstep 0 {ω | ∃ j ≤ m, 2 * lam ≤ |(Lsum rstep j ω : ℝ)|}).toReal ≤
      (3 * ∫ s, bound q lstep rstep s ^ 2 ∂q) * m / lam ^ 2 +
        rDriftConst q lstep rstep * (2 * persistConst (q.map lstep) * √m) / lam := by
  set P := Phat q lstep 0
  have hsub : {ω : ℕ → α | ∃ j ≤ m, 2 * lam ≤ |(Lsum rstep j ω : ℝ)|} ⊆
      {ω | ∃ j ≤ m, lam ≤ |Nproc q lstep rstep j ω|} ∪ {ω | lam ≤ Sproc q lstep rstep m ω} := by
    rintro ω ⟨j, hj, h⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    have h1 := hcon.1 j hj
    have h2 := hcon.2
    rw [Lsum_rstep_eq (q := q) (lstep := lstep)] at h
    have hS0 := Sproc_nonneg hR j ω
    have hSj := Sproc_mono hR hj ω
    have : |Nproc q lstep rstep j ω - Sproc q lstep rstep j ω| ≤
        |Nproc q lstep rstep j ω| + Sproc q lstep rstep j ω := by
      calc _ ≤ |Nproc q lstep rstep j ω| + |Sproc q lstep rstep j ω| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg hS0]
    linarith
  have hSint : Integrable (Sproc q lstep rstep m) P := by
    unfold Sproc
    refine integrable_finsetSum _ fun i _ => ?_
    refine Integrable.of_bound (C := rDriftConst q lstep rstep) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((stronglyMeasurable_level_comp (lstep := lstep) (α := α) 0 i
        (Dstep q lstep rstep)).mono ((coordFiltration α).le i)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Dstep_nonneg hR _)]; exact Dstep_le hR _
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun ω => Sproc_nonneg hR m ω) hSint lam
  have hB : P.real {ω | lam ≤ Sproc q lstep rstep m ω} ≤
      rDriftConst q lstep rstep * (2 * persistConst (q.map lstep) * √m) / lam := by
    rw [le_div_iff₀ hlam, mul_comm]
    exact hmk.trans (integral_Sproc_le hR m)
  have hA := Phat_zero_Nmax_le hR hη hmom m hlam
  calc (P {ω | ∃ j ≤ m, 2 * lam ≤ |(Lsum rstep j ω : ℝ)|}).toReal
      ≤ (P ({ω | ∃ j ≤ m, lam ≤ |Nproc q lstep rstep j ω|} ∪
          {ω | lam ≤ Sproc q lstep rstep m ω})).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (P {ω | ∃ j ≤ m, lam ≤ |Nproc q lstep rstep j ω|}).toReal +
        (P {ω | lam ≤ Sproc q lstep rstep m ω}).toReal := by
        have := measureReal_union_le (μ := P) {ω | ∃ j ≤ m, lam ≤ |Nproc q lstep rstep j ω|}
          {ω | lam ≤ Sproc q lstep rstep m ω}
        simpa [Measure.real] using this
    _ ≤ _ := add_le_add hA hB

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
