module

public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.Diffusive.diffusiveWalk
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Infrastructure.Walk.Donsker.Planar
public import BipolarBusemann.Infrastructure.Walk.Donsker.Gaussian

/-!
# The frozen walk as a planar i.i.d. walk: coordinates, moments, covariance

The normalised coordinates `L(ζ i) / σ_L` and `R(ζ i) / σ_R` of the increments of the frozen walk
under `W.lawN = ⊗ ν` are i.i.d. pairs, centred, with variances `1` and covariance `ρ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

/-- The normalised first coordinate `L(ζ i) / σ_L` of the `i`-th increment. -/
def normStepX (i : ℕ) (ζ : ℕ → Step) : ℝ := ((Lstep (ζ i) : ℤ) : ℝ) / W.sigmaL

/-- The normalised second coordinate `R(ζ i) / σ_R` of the `i`-th increment. -/
def normStepY (i : ℕ) (ζ : ℕ → Step) : ℝ := ((Rstep (ζ i) : ℤ) : ℝ) / W.sigmaR

theorem variance_Lstep_eq : Var[fun s ↦ ((Lstep s : ℤ) : ℝ); W.nu] = ∫ s, ((Lstep s : ℤ) : ℝ) ^ 2 ∂W.nu := by
  rw [variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable (integral_Lstep W)]

theorem variance_Rstep_eq : Var[fun s ↦ ((Rstep s : ℤ) : ℝ); W.nu] = ∫ s, ((Rstep s : ℤ) : ℝ) ^ 2 ∂W.nu := by
  rw [variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable (integral_Rstep W)]

theorem variance_Lstep_pos : 0 < Var[fun s ↦ ((Lstep s : ℤ) : ℝ); W.nu] := by
  rw [variance_Lstep_eq]
  have := SkipFreeStepLaw.stepVar_pos (p := W.nu.map Lstep)
  simpa [stepVar, integral_map measurable_Lstep.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable] using this

theorem integrable_sq_Rstep : Integrable (fun s ↦ ((Rstep s : ℤ) : ℝ) ^ 2) W.nu := by
    refine ((integrable_Rstep_moment W).add (integrable_const (1 : ℝ))).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    set x : ℝ := |((Rstep s : ℤ) : ℝ)| with hx
    have hx0 : 0 ≤ x := abs_nonneg _
    have e : ((Rstep s : ℤ) : ℝ) ^ 2 = x ^ 2 := (sq_abs _).symm
    simp only [Real.norm_eq_abs, Pi.add_apply, e]
    rw [abs_of_nonneg (by positivity)]
    rcases le_or_gt x 1 with h | h
    · have : x ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ x ^ (2 + W.η) := Real.rpow_nonneg hx0 _
      linarith
    · have : x ^ (2 : ℝ) ≤ x ^ (2 + W.η) :=
        Real.rpow_le_rpow_of_exponent_le h.le (by linarith [W.η_pos])
      rw [Real.rpow_two] at this
      linarith

theorem variance_Rstep_pos : 0 < Var[fun s ↦ ((Rstep s : ℤ) : ℝ); W.nu] := by
  rw [variance_Rstep_eq]
  have hint := integrable_sq_Rstep W
  rw [integral_pos_iff_support_of_nonneg (fun s ↦ sq_nonneg _) hint]
  refine lt_of_lt_of_le ?_ (measure_mono (s := {Step.east}) fun s hs ↦ ?_)
  · rw [nu_singleton, nuMass_east]; exact c_pos W
  · simp only [Set.mem_singleton_iff] at hs
    subst hs
    simp [Function.mem_support]

theorem sigmaL_pos : 0 < W.sigmaL := by
  unfold Weights.sigmaL
  exact Real.sqrt_pos.2 (variance_Lstep_pos W)

theorem sigmaR_pos : 0 < W.sigmaR := by
  unfold Weights.sigmaR
  exact Real.sqrt_pos.2 (variance_Rstep_pos W)

theorem sigmaL_sq : W.sigmaL ^ 2 = Var[fun s ↦ ((Lstep s : ℤ) : ℝ); W.nu] := by
  unfold Weights.sigmaL
  exact Real.sq_sqrt (variance_nonneg _ _)

theorem sigmaR_sq : W.sigmaR ^ 2 = Var[fun s ↦ ((Rstep s : ℤ) : ℝ); W.nu] := by
  unfold Weights.sigmaR
  exact Real.sq_sqrt (variance_nonneg _ _)

instance instIsProbabilityMeasureLawN : IsProbabilityMeasure W.lawN := by
  unfold Weights.lawN; infer_instance

theorem lawN_map_eval (i : ℕ) : W.lawN.map (fun ζ ↦ ζ i) = W.nu :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ W.nu) i

theorem measurable_normStepX (i : ℕ) : Measurable (normStepX W i) :=
  (measurable_of_countable (fun s : Step ↦ ((Lstep s : ℤ) : ℝ) / W.sigmaL)).comp
    (measurable_pi_apply i)

theorem measurable_normStepY (i : ℕ) : Measurable (normStepY W i) :=
  (measurable_of_countable (fun s : Step ↦ ((Rstep s : ℤ) : ℝ) / W.sigmaR)).comp
    (measurable_pi_apply i)

/-- The normalised increment pairs are independent under `W.lawN`. -/
theorem iIndepFun_normStepXY :
    iIndepFun (fun i ζ ↦ (normStepX W i ζ, normStepY W i ζ)) W.lawN := by
  have := iIndepFun_infinitePi (P := fun _ : ℕ ↦ W.nu)
    (X := fun _ (s : Step) ↦ (((Lstep s : ℤ) : ℝ) / W.sigmaL, ((Rstep s : ℤ) : ℝ) / W.sigmaR))
    (fun _ ↦ measurable_of_countable _)
  exact this

/-- The normalised increment pairs are identically distributed under `W.lawN`. -/
theorem identDistrib_normStepXY (i : ℕ) :
    IdentDistrib (fun ζ ↦ (normStepX W i ζ, normStepY W i ζ)) (fun ζ ↦ (normStepX W 0 ζ, normStepY W 0 ζ))
      W.lawN W.lawN := by
  set F : Step → ℝ × ℝ := fun s ↦
    (((Lstep s : ℤ) : ℝ) / W.sigmaL, ((Rstep s : ℤ) : ℝ) / W.sigmaR) with hF
  have hFm : Measurable F := measurable_of_countable _
  refine ⟨(hFm.comp (measurable_pi_apply i)).aemeasurable, (hFm.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  have h1 : (fun ζ : ℕ → Step ↦ (normStepX W i ζ, normStepY W i ζ)) = F ∘ (fun ζ ↦ ζ i) := rfl
  have h0 : (fun ζ : ℕ → Step ↦ (normStepX W 0 ζ, normStepY W 0 ζ)) = F ∘ (fun ζ ↦ ζ 0) := rfl
  rw [h1, h0, ← Measure.map_map hFm (measurable_pi_apply i), ← Measure.map_map hFm
    (measurable_pi_apply 0), lawN_map_eval, lawN_map_eval]

/-- The function `s ↦ L(s) / σ_L` on `Step`. -/
def fX (s : Step) : ℝ := ((Lstep s : ℤ) : ℝ) / W.sigmaL

def fY (s : Step) : ℝ := ((Rstep s : ℤ) : ℝ) / W.sigmaR

theorem fX_eq : fX W = fun s ↦ ((Lstep s : ℤ) : ℝ) / W.sigmaL := rfl

theorem fY_eq : fY W = fun s ↦ ((Rstep s : ℤ) : ℝ) / W.sigmaR := rfl

theorem normStepX_zero : normStepX W 0 = fX W ∘ (fun ζ ↦ ζ 0) := rfl

theorem normStepY_zero : normStepY W 0 = fY W ∘ (fun ζ ↦ ζ 0) := rfl

theorem normStepX_zero' : normStepX W 0 = fun ζ ↦ fX W (ζ 0) := rfl

theorem normStepY_zero' : normStepY W 0 = fun ζ ↦ fY W (ζ 0) := rfl

theorem integral_normStepX : W.lawN[normStepX W 0] = 0 := by
  rw [normStepX_zero', ← integral_map (measurable_pi_apply 0).aemeasurable
    (measurable_of_countable (fX W)).aestronglyMeasurable, lawN_map_eval]
  simp only [fX]
  rw [integral_div, integral_Lstep W, zero_div]

theorem integral_normStepY : W.lawN[normStepY W 0] = 0 := by
  rw [normStepY_zero', ← integral_map (measurable_pi_apply 0).aemeasurable
    (measurable_of_countable (fY W)).aestronglyMeasurable, lawN_map_eval]
  simp only [fY]
  rw [integral_div, integral_Rstep W, zero_div]

theorem memLp_normStepX : MemLp (normStepX W 0) 2 W.lawN := by
  rw [normStepX_zero, ← memLp_map_measure_iff (measurable_of_countable (fX W)).aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable, lawN_map_eval]
  refine (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 ?_
  have := (integrable_Lstep_sq W).div_const (W.sigmaL ^ 2)
  refine this.congr (Eventually.of_forall fun s ↦ ?_)
  simp [fX, div_pow]

theorem memLp_normStepY : MemLp (normStepY W 0) 2 W.lawN := by
  rw [normStepY_zero, ← memLp_map_measure_iff (measurable_of_countable (fY W)).aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable, lawN_map_eval]
  refine (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 ?_
  have : Integrable (fun s : Step ↦ ((Rstep s : ℤ) : ℝ) ^ 2) W.nu := integrable_sq_Rstep W
  have := this.div_const (W.sigmaR ^ 2)
  refine this.congr (Eventually.of_forall fun s ↦ ?_)
  simp [fY, div_pow]

theorem variance_normStepX : Var[normStepX W 0; W.lawN] = 1 := by
  rw [normStepX_zero, ← variance_map (measurable_of_countable (fX W)).aemeasurable
    (measurable_pi_apply 0).aemeasurable, lawN_map_eval,
    ← covariance_self (measurable_of_countable _).aemeasurable]
  rw [fX_eq, covariance_fun_div_left, covariance_fun_div_right,
    covariance_self (measurable_of_countable _).aemeasurable, ← sigmaL_sq]
  have := (sigmaL_pos W).ne'
  field_simp

theorem variance_normStepY : Var[normStepY W 0; W.lawN] = 1 := by
  rw [normStepY_zero, ← variance_map (measurable_of_countable (fY W)).aemeasurable
    (measurable_pi_apply 0).aemeasurable, lawN_map_eval,
    ← covariance_self (measurable_of_countable _).aemeasurable]
  rw [fY_eq, covariance_fun_div_left, covariance_fun_div_right,
    covariance_self (measurable_of_countable _).aemeasurable, ← sigmaR_sq]
  have := (sigmaR_pos W).ne'
  field_simp

theorem covariance_normStepXY : cov[normStepX W 0, normStepY W 0; W.lawN] = W.rho := by
  rw [normStepX_zero', normStepY_zero', ← covariance_map_fun (measurable_of_countable (fX W)).aestronglyMeasurable
    (measurable_of_countable (fY W)).aestronglyMeasurable (measurable_pi_apply 0).aemeasurable,
    lawN_map_eval]
  rw [fX_eq, fY_eq, Weights.rho, covariance_fun_div_left, covariance_fun_div_right]
  have := (sigmaL_pos W).ne'
  have := (sigmaR_pos W).ne'
  field_simp
  rfl

open BipolarBusemann.Infrastructure.Walk.Donsker in
/-- The frozen `diffusiveWalk` is the pair of rescaled step paths of the normalised coordinates. -/
theorem diffusiveWalk_eq (n : ℕ) (ζ : ℕ → Step) (t : ℝ≥0) :
    diffusiveWalk W.sigmaL W.sigmaR n ζ t =
      (walkPath (normStepX W) n ζ (t : ℝ), walkPath (normStepY W) n ζ (t : ℝ)) := by
  have hfl : ⌊(n : ℝ≥0) * t⌋₊ = ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
    have h := Nonneg.nat_floor_coe ((n : ℝ≥0) * t)
    refine h.symm.trans ?_
    rfl
  simp only [diffusiveWalk, walkPath, hfl, ZwalkN, normStepX, normStepY, Prod.fst_sum, Prod.snd_sum,
    Int.cast_sum, ← Finset.sum_div, Prod.mk.injEq]
  have hsL := (sigmaL_pos W).ne'
  have hsR := (sigmaR_pos W).ne'
  rcases eq_or_ne (√(n : ℝ)) 0 with h | h
  · simp [h]
  · constructor
    · change _ / (W.sigmaL * √(n : ℝ)) = (√(n : ℝ))⁻¹ * ((∑ i ∈ _, ((ζ i).vec.1 : ℝ)) / W.sigmaL)
      field_simp
    · change _ / (W.sigmaR * √(n : ℝ)) = (√(n : ℝ))⁻¹ * ((∑ i ∈ _, ((ζ i).vec.2 : ℝ)) / W.sigmaR)
      field_simp

open BipolarBusemann.Infrastructure.Walk.Donsker in
/-- **Oscillation bound for the frozen walk (IP1b, instantiated).**  For every `T`, `ε`, `η > 0`
there is `δ > 0` such that, for all large `n`, the probability under `W.lawN` that the rescaled walk
`diffusiveWalk σ_L σ_R n ζ` moves by more than `ε` (sup distance) between two times `s, t ≤ T` at
distance at most `δ` is at most `η`. -/
theorem diffusiveWalk_oscillation {T : ℝ≥0} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      W.lawN {ζ | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
        ε < dist (diffusiveWalk W.sigmaL W.sigmaR n ζ t) (diffusiveWalk W.sigmaL W.sigmaR n ζ s)} ≤
        ENNReal.ofReal η := by
  obtain ⟨δ, hδ, h⟩ := planar_exists_delta_oscillation (P := W.lawN) (X := normStepX W) (Y := normStepY W)
    (measurable_normStepX W) (measurable_normStepY W) (iIndepFun_normStepXY W) (identDistrib_normStepXY W)
    (integral_normStepX W) (integral_normStepY W) (memLp_normStepX W) (memLp_normStepY W) (T := (T : ℝ)) T.2 hε hη
  refine ⟨δ, hδ, h.mono fun n hn ↦ le_trans (measure_mono ?_) hn⟩
  rintro ζ ⟨s, t, hs, ht, hd, hlt⟩
  refine ⟨s, ⟨s.2, by exact_mod_cast hs⟩, t, ⟨t.2, by exact_mod_cast ht⟩, ?_, ?_⟩
  · simpa [NNReal.dist_eq, Real.dist_eq] using hd
  · rw [diffusiveWalk_eq, diffusiveWalk_eq] at hlt
    exact hlt

open BipolarBusemann.Infrastructure.Walk.Donsker in
/-- **Finite-dimensional convergence for the frozen walk (IP1a, instantiated).**  Let
`G : Ω' → (ℝ × ℝ)^k` be a centred Gaussian vector with independent blocks of covariance
`(t_{j+1} - t_j) · [[1, ρ], [ρ, 1]]` (expressed through the law of every linear functional).  Then
the increments of the rescaled walk `diffusiveWalk σ_L σ_R n ζ` over `[t_j, t_{j+1}]` converge
jointly in distribution under `W.lawN` to `G`.  Non-vacuity: `exists_planarGaussian`. -/
theorem diffusiveWalk_increments_tendstoInDistribution {t : ℕ → ℝ≥0} (ht : Monotone t) {k : ℕ}
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → Fin k → ℝ × ℝ} (hGm : AEMeasurable G P')
    (hG : ∀ g : Fin k → ℝ × ℝ, HasLaw
      (fun ω ↦ ∑ j : Fin k, ((g j).1 * (G ω j).1 + (g j).2 * (G ω j).2))
      (gaussianReal 0 (∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
        ((g j).1 ^ 2 + 2 * W.rho * (g j).1 * (g j).2 + (g j).2 ^ 2)).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ζ : ℕ → Step) (j : Fin k) ↦
        diffusiveWalk W.sigmaL W.sigmaR n ζ (t (j + 1)) - diffusiveWalk W.sigmaL W.sigmaR n ζ (t j))
      atTop G (fun _ ↦ W.lawN) P' := by
  have htR : Monotone fun j ↦ ((t j : ℝ≥0) : ℝ) := fun a b h ↦ NNReal.coe_le_coe.2 (ht h)
  have hmain := planar_tendstoInDistribution_increments (P := W.lawN) (P' := P')
    (X := normStepX W) (Y := normStepY W) (iIndepFun_normStepXY W) (identDistrib_normStepXY W)
    (integral_normStepX W) (integral_normStepY W) (memLp_normStepX W) (memLp_normStepY W) htR (t 0).2 hGm
    (fun g ↦ by
      have h := hG g
      rw [variance_normStepX, variance_normStepY, covariance_normStepXY]
      have hs : ∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
          ((g j).1 ^ 2 * 1 + (g j).2 ^ 2 * 1 + 2 * (g j).1 * (g j).2 * W.rho) =
          ∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
            ((g j).1 ^ 2 + 2 * W.rho * (g j).1 * (g j).2 + (g j).2 ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs]
      exact h)
  refine hmain.congr (fun n ↦ Eventually.of_forall fun ζ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  funext j
  dsimp only
  rw [diffusiveWalk_eq, diffusiveWalk_eq, Prod.mk_sub_mk,
    walkPath_sub_eq _ n ζ (NNReal.coe_nonneg _) (htR (Nat.le_succ _)),
    walkPath_sub_eq _ n ζ (NNReal.coe_nonneg _) (htR (Nat.le_succ _))]

theorem rho_sq_le_one : W.rho ^ 2 ≤ 1 := by
  open BipolarBusemann.Infrastructure.Walk.Donsker in
  have h1 := variance_linComb (memLp_normStepX W) (memLp_normStepY W) 1 1
  have h2 := variance_linComb (memLp_normStepX W) (memLp_normStepY W) 1 (-1)
  rw [variance_normStepX, variance_normStepY, covariance_normStepXY] at h1 h2
  have a1 := variance_nonneg (fun ζ ↦ 1 * normStepX W 0 ζ + 1 * normStepY W 0 ζ) W.lawN
  have a2 := variance_nonneg (fun ζ ↦ 1 * normStepX W 0 ζ + (-1) * normStepY W 0 ζ) W.lawN
  rw [h1] at a1
  rw [h2] at a2
  nlinarith

/-- The cumulative-sum map on `(ℝ × ℝ)^k`: `(x_j) ↦ (∑_{l ≤ j} x_l)_j`. -/
def cumSumVec {k : ℕ} (x : Fin k → ℝ × ℝ) : Fin k → ℝ × ℝ :=
  fun j ↦ ∑ l ∈ Finset.univ.filter (· ≤ j), x l

theorem continuous_cumSumVec {k : ℕ} : Continuous (cumSumVec (k := k)) := by
  unfold cumSumVec
  fun_prop

theorem sum_filter_le_sub {k : ℕ} (f : ℕ → ℝ × ℝ) (j : Fin k) :
    ∑ l ∈ Finset.univ.filter (· ≤ j), (f ((l : ℕ) + 1) - f l) = f ((j : ℕ) + 1) - f 0 := by
  have h1 : ∑ l ∈ Finset.univ.filter (· ≤ j), (f ((l : ℕ) + 1) - f l) =
      ∑ l : Fin k, if (l : ℕ) ≤ j then (f ((l : ℕ) + 1) - f l) else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ ↦ if_congr Fin.val_fin_le.symm rfl rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun l ↦ if l ≤ (j : ℕ) then (f (l + 1) - f l) else 0) k,
    ← Finset.sum_filter]
  have : Finset.filter (fun l ↦ l ≤ (j : ℕ)) (Finset.range k) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    have := j.2
    omega
  rw [this, Finset.sum_range_sub]

theorem diffusiveWalk_zero (n : ℕ) (ζ : ℕ → Step) :
    diffusiveWalk W.sigmaL W.sigmaR n ζ 0 = 0 := by
  simp [diffusiveWalk, ZwalkN]

/-- **Finite-dimensional convergence of the path values (IP1a, instantiated).**  With `t 0 = 0`, the
vector `(diffusiveWalk σ_L σ_R n ζ (t_{j+1}))_{j<k}` converges in distribution under `W.lawN` to the
cumulative sums of the Gaussian increments `G`. -/
theorem diffusiveWalk_tendstoInDistribution {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0)
    {k : ℕ} {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → Fin k → ℝ × ℝ} (hGm : AEMeasurable G P')
    (hG : ∀ g : Fin k → ℝ × ℝ, HasLaw
      (fun ω ↦ ∑ j : Fin k, ((g j).1 * (G ω j).1 + (g j).2 * (G ω j).2))
      (gaussianReal 0 (∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
        ((g j).1 ^ 2 + 2 * W.rho * (g j).1 * (g j).2 + (g j).2 ^ 2)).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ζ : ℕ → Step) (j : Fin k) ↦
        diffusiveWalk W.sigmaL W.sigmaR n ζ (t (j + 1)))
      atTop (fun ω ↦ cumSumVec (G ω)) (fun _ ↦ W.lawN) P' := by
  have h := (diffusiveWalk_increments_tendstoInDistribution W ht hGm hG).continuous_comp
    (continuous_cumSumVec (k := k))
  refine h.congr (fun n ↦ Eventually.of_forall fun ζ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  funext j
  simp only [Function.comp, cumSumVec]
  rw [sum_filter_le_sub (fun l ↦ diffusiveWalk W.sigmaL W.sigmaR n ζ (t l)) j, ht0,
    diffusiveWalk_zero, sub_zero]

/-- **Non-vacuity and convergence.**  For every grid `t`, the limit vector `G` of the
finite-dimensional theorems exists on a probability space, and the increments of the rescaled walk
converge to it. -/
theorem exists_gaussian_diffusiveWalk_increments {t : ℕ → ℝ≥0} (ht : Monotone t) (k : ℕ) :
    ∃ (G : (Fin k × Fin 2 → ℝ) → Fin k → ℝ × ℝ), Measurable G ∧
      (∀ g : Fin k → ℝ × ℝ, HasLaw
        (fun ω ↦ ∑ j : Fin k, ((g j).1 * (G ω j).1 + (g j).2 * (G ω j).2))
        (gaussianReal 0 (∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
          ((g j).1 ^ 2 + 2 * W.rho * (g j).1 * (g j).2 + (g j).2 ^ 2)).toNNReal)
        (Measure.pi fun _ : Fin k × Fin 2 ↦ gaussianReal 0 1)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ζ : ℕ → Step) (j : Fin k) ↦
          diffusiveWalk W.sigmaL W.sigmaR n ζ (t (j + 1)) -
            diffusiveWalk W.sigmaL W.sigmaR n ζ (t j))
        atTop G (fun _ ↦ W.lawN) (Measure.pi fun _ : Fin k × Fin 2 ↦ gaussianReal 0 1) := by
  obtain ⟨G, hGm, hG⟩ := BipolarBusemann.Infrastructure.Walk.Donsker.exists_planarGaussian W.rho (rho_sq_le_one W)
    (fun j : Fin k ↦ (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)))
    (fun j ↦ sub_nonneg.2 (NNReal.coe_le_coe.2 (ht (Nat.le_succ _))))
  exact ⟨G, hGm, hG, diffusiveWalk_increments_tendstoInDistribution W ht hGm.aemeasurable hG⟩

end BipolarBusemann.Internal.Walk

end
