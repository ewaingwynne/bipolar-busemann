module

public import BipolarBusemann.Internal.Walk.ComparisonLimit
public import BipolarBusemann.Internal.Walk.ComparisonDef

/-!
# Weak convergence of the killed, truncated walk functional (packet IP3, deliverable 1)

For `G ≥ 0` bounded continuous and `K ≥ 0`, along any sequence with `n_i → ∞` and
`x_i / (σ_L √n_i) → y > 0`,

`E[G(condWalk) · min((x_i + L_N)⁺/(σ_L √n_i), K) · 1{x_i + L_j ≥ 0, j ≤ N}]
   → E[G(y + B⁰_{tⱼ}, ρ B⁰_{tⱼ} + c B¹_{tⱼ}) · min((y + B⁰_{t_last})⁺, K) · 1{y + B⁰ > 0 on [0, t_last]}]`

(`tendsto_integral_alive_trunc`).  The discrete survival indicator is sandwiched between the continuous
functions `unitClamp (m (N+1))` and `unitClamp (m (N+1) + 1)` of the running minimum `m` of the polygonal
path, which converge to `1{m > 0}` and `1{m ≥ 0}`; the two limits agree because the boundary
`{m = 0}` is null for Brownian motion started at `y > 0`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology
open BipolarBusemann.Infrastructure.Walk.Cond BipolarBusemann.Infrastructure.Walk.Donsker
  BipolarBusemann.Infrastructure.Walk.CondWalk
open BipolarBusemann.Infrastructure.Brownian (w4Measure)

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

/-- The lower sandwich function `unitClamp (m (N+1))`. -/
def phiLow (N : ℕ) (m : ℝ) : ℝ := unitClamp (m * ((N : ℝ) + 1))

/-- The upper sandwich function `unitClamp (m (N+1) + 1)`. -/
def phiUp (N : ℕ) (m : ℝ) : ℝ := unitClamp (m * ((N : ℝ) + 1) + 1)

theorem continuous_phiLow (N : ℕ) : Continuous (phiLow N) :=
  continuous_unitClamp.comp (continuous_id.mul continuous_const)

theorem continuous_phiUp (N : ℕ) : Continuous (phiUp N) :=
  continuous_unitClamp.comp ((continuous_id.mul continuous_const).add continuous_const)

theorem mul_succ_nonpos {m : ℝ} (h : m ≤ 0) (N : ℕ) : m * ((N : ℝ) + 1) ≤ 0 := by
  have : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  nlinarith

theorem mul_succ_nonneg {m : ℝ} (h : 0 ≤ m) (N : ℕ) : 0 ≤ m * ((N : ℝ) + 1) := by
  have : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  nlinarith

theorem phiLow_le_indNonneg (N : ℕ) (m : ℝ) : phiLow N m ≤ indNonneg m := by
  unfold phiLow indNonneg
  by_cases h : 0 ≤ m
  · rw [if_pos h]; exact unitClamp_le_one _
  · push Not at h
    rw [if_neg (not_le.2 h), unitClamp_of_nonpos (mul_succ_nonpos h.le N)]

theorem indPos_le_phiUp (N : ℕ) (m : ℝ) : indPos m ≤ phiUp N m := by
  unfold phiUp indPos
  by_cases h : 0 < m
  · rw [if_pos h, unitClamp_of_one_le]
    have := mul_succ_nonneg h.le N
    linarith
  · rw [if_neg h]; exact unitClamp_nonneg _

theorem phiLow_le_indPos (N : ℕ) (m : ℝ) : phiLow N m ≤ indPos m := by
  unfold phiLow indPos
  by_cases h : 0 < m
  · rw [if_pos h]; exact unitClamp_le_one _
  · push Not at h
    rw [if_neg (not_lt.2 h), unitClamp_of_nonpos (mul_succ_nonpos h N)]

theorem indNonneg_le_phiUp (N : ℕ) (m : ℝ) : indNonneg m ≤ phiUp N m := by
  unfold phiUp indNonneg
  by_cases h : 0 ≤ m
  · rw [if_pos h, unitClamp_of_one_le]
    have := mul_succ_nonneg h N
    linarith
  · rw [if_neg h]; exact unitClamp_nonneg _

theorem indPos_le_indNonneg (m : ℝ) : indPos m ≤ indNonneg m := by
  unfold indPos indNonneg
  by_cases h : 0 < m
  · rw [if_pos h, if_pos h.le]
  · rw [if_neg h]; split_ifs <;> norm_num

theorem phiLow_nonneg (N : ℕ) (m : ℝ) : 0 ≤ phiLow N m := unitClamp_nonneg _
theorem phiLow_le_one (N : ℕ) (m : ℝ) : phiLow N m ≤ 1 := unitClamp_le_one _
theorem phiUp_nonneg (N : ℕ) (m : ℝ) : 0 ≤ phiUp N m := unitClamp_nonneg _
theorem phiUp_le_one (N : ℕ) (m : ℝ) : phiUp N m ≤ 1 := unitClamp_le_one _

theorem tendsto_phiLow (m : ℝ) : Tendsto (fun N : ℕ ↦ phiLow N m) atTop (𝓝 (indPos m)) := by
  by_cases h : 0 < m
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / m)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    unfold phiLow indPos
    rw [if_pos h, unitClamp_of_one_le]
    have : 1 / m < (N : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [div_lt_iff₀ h] at this
    nlinarith
  · push Not at h
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
    unfold phiLow indPos
    rw [if_neg (not_lt.2 h)]
    exact (unitClamp_of_nonpos (mul_succ_nonpos h N)).symm

theorem tendsto_phiUp (m : ℝ) : Tendsto (fun N : ℕ ↦ phiUp N m) atTop (𝓝 (indNonneg m)) := by
  by_cases h : 0 ≤ m
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
    unfold phiUp indNonneg
    rw [if_pos h]
    refine (unitClamp_of_one_le ?_).symm
    have := mul_succ_nonneg h N
    linarith
  · push Not at h
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (-m))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    unfold phiUp indNonneg
    rw [if_neg (not_le.2 h)]
    refine (unitClamp_of_nonpos ?_).symm
    have : 1 / (-m) < (N : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [div_lt_iff₀ (by linarith)] at this
    nlinarith

theorem measurable_indPos : Measurable indPos :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem measurable_indNonneg : Measurable indNonneg :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem tendsto_floor_div {ι : Type*} {l : Filter ι} (n : ι → ℕ) (hn : Tendsto n l atTop)
    (t : ℝ≥0) : Tendsto (fun i ↦ ((⌊(n i : ℝ) * (t : ℝ)⌋₊ : ℕ) : ℝ) / (n i : ℝ)) l
      (𝓝 (t : ℝ)) := by
  have hinv : Tendsto (fun i ↦ 1 / (n i : ℝ)) l (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hn
    simpa [Function.comp_def] using this
  have hlow : Tendsto (fun i ↦ (t : ℝ) - 1 / (n i : ℝ)) l (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually_gt_atTop 0] with i hi
    have hi' : (0 : ℝ) < n i := by exact_mod_cast hi
    have h1 : (n i : ℝ) * (t : ℝ) < ⌊(n i : ℝ) * (t : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hi']
    have : ((t : ℝ) - 1 / (n i : ℝ)) * (n i : ℝ) = (n i : ℝ) * (t : ℝ) - 1 := by
      field_simp
    rw [this]; linarith
  · filter_upwards [hn.eventually_gt_atTop 0] with i hi
    have hi' : (0 : ℝ) < n i := by exact_mod_cast hi
    rw [div_le_iff₀ hi']
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n i : ℝ) * (t : ℝ))
    linarith

variable (W : Weights)

theorem tendsto_gridPar {ι : Type*} {l : Filter ι} (n x : ι → ℕ) (hn : Tendsto n l atTop) {y : ℝ}
    (hx : Tendsto (fun i ↦ (x i : ℝ) / (W.sigmaL * √(n i : ℝ))) l (𝓝 y)) {k : ℕ}
    (t : Fin (k + 1) → ℝ≥0) :
    Tendsto (fun i ↦ gridPar W (n i) (x i) t) l (𝓝 (limPar y t)) := by
  refine hx.prodMk_nhds (tendsto_pi_nhds.2 fun j ↦ ?_)
  exact tendsto_floor_div n hn (t j)

theorem Fn_poly_eq {k : ℕ} {n : ℕ} (hn : 0 < n) (x : ℕ) (t : Fin (k + 1) → ℝ≥0)
    (G : (Fin (k + 1) → ℝ × ℝ) → ℝ) (K : ℝ) (ζ : ℕ → Step) :
    Fn G indNonneg K (gridPar W n x t, polyDiffusive W n ζ) =
      G (fun j ↦ condWalk W n x ζ (t j)) *
        (min (max (((x : ℝ) + ((Lsum Lstep ⌊(n : ℝ) * (t (Fin.last k) : ℝ)⌋₊ ζ : ℤ) : ℝ)) /
          (W.sigmaL * √(n : ℝ))) 0) K *
          (if ∀ j ≤ ⌊(n : ℝ) * (t (Fin.last k) : ℝ)⌋₊, 0 ≤ (x : ℤ) + Lsum Lstep j ζ then 1 else 0)) := by
  unfold Fn
  simp only
  rw [shiftPts_polyDiffusive W hn, wgt_polyDiffusive W hn]
  congr 3
  unfold indNonneg
  by_cases h : ∀ j ≤ ⌊(n : ℝ) * (t (Fin.last k) : ℝ)⌋₊, 0 ≤ (x : ℤ) + Lsum Lstep j ζ
  · rw [if_pos h, if_pos ((alive_iff_minVal_nonneg W hn x t ζ).1 h)]
  · rw [if_neg h, if_neg (fun h' ↦ h ((alive_iff_minVal_nonneg W hn x t ζ).2 h'))]

/-- **Weak convergence of the killed truncated walk functional (deliverable 1).** -/
theorem tendsto_integral_alive_trunc {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (n x : ι → ℕ) (hn : Tendsto n l atTop) {y : ℝ} (hy : 0 < y)
    (hx : Tendsto (fun i ↦ (x i : ℝ) / (W.sigmaL * √(n i : ℝ))) l (𝓝 y)) {k : ℕ}
    (t : Fin (k + 1) → ℝ≥0) (ht0 : 0 < t (Fin.last k))
    {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C)
    (hG0 : ∀ z, 0 ≤ G z) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun i ↦ ∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) *
        (min (max (((x i : ℝ) + ((Lsum Lstep ⌊(n i : ℝ) * (t (Fin.last k) : ℝ)⌋₊ ζ : ℤ) : ℝ)) /
          (W.sigmaL * √(n i : ℝ))) 0) K *
          (if ∀ j ≤ ⌊(n i : ℝ) * (t (Fin.last k) : ℝ)⌋₊,
            0 ≤ (x i : ℤ) + Lsum Lstep j ζ then 1 else 0)) ∂W.lawN) l
      (𝓝 (∫ ω, Fn G indPos K (limPar y t, planarPath W.rho ω) ∂w4Measure)) := by
  set θ₀ : Par k := limPar y t with hθ₀
  have hXZ := tendstoInDistribution_polyDiffusive_planar_comp W n hn
  have hθ := tendsto_gridPar W n x hn hx t
  have hZm : Measurable (planarPath W.rho) := by
    exact measurable_planarPath _
  set Λ : ℝ := ∫ ω, Fn G indPos K (θ₀, planarPath W.rho ω) ∂w4Measure with hΛ
  have hbd : ∀ (φ : ℝ → ℝ), (∀ m, 0 ≤ φ m) → (∀ m, φ m ≤ 1) → ∀ p, |Fn G φ K p| ≤ C * K :=
    fun φ h0 h1 p ↦ abs_Fn_le hGb h0 h1 hK p
  -- the limits of the sandwich integrals
  have hlowlim : Tendsto (fun N : ℕ ↦ ∫ ω, Fn G (phiLow N) K (θ₀, planarPath W.rho ω) ∂w4Measure) atTop (𝓝 Λ) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * K) (fun N ↦ ?_)
      (integrable_const _) (fun N ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_Fn_comp hG (continuous_phiLow N).measurable K θ₀ hZm).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hbd _ (phiLow_nonneg N) (phiLow_le_one N) _
    · unfold Fn
      exact ((tendsto_phiLow _).const_mul _).const_mul _
  have hup : Tendsto (fun N : ℕ ↦ ∫ ω, Fn G (phiUp N) K (θ₀, planarPath W.rho ω) ∂w4Measure) atTop
      (𝓝 (∫ ω, Fn G indNonneg K (θ₀, planarPath W.rho ω) ∂w4Measure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * K) (fun N ↦ ?_)
      (integrable_const _) (fun N ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_Fn_comp hG (continuous_phiUp N).measurable K θ₀ hZm).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hbd _ (phiUp_nonneg N) (phiUp_le_one N) _
    · unfold Fn
      exact ((tendsto_phiUp _).const_mul _).const_mul _
  have hΛeq : ∫ ω, Fn G indNonneg K (θ₀, planarPath W.rho ω) ∂w4Measure = Λ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_minVal_planar W.rho hy t ht0] with ω hω
    unfold Fn indPos indNonneg
    by_cases h : 0 ≤ minVal θ₀ (planarPath W.rho ω)
    · rw [if_pos h, if_pos (hω h)]
    · have : ¬ 0 < minVal θ₀ (planarPath W.rho ω) := fun h' ↦ h h'.le
      rw [if_neg h, if_neg this]
  rw [hΛeq] at hup
  -- identify the middle integral with the functional on the polygonal path
  have hmid : ∀ᶠ i in l, (∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) *
        (min (max (((x i : ℝ) + ((Lsum Lstep ⌊(n i : ℝ) * (t (Fin.last k) : ℝ)⌋₊ ζ : ℤ) : ℝ)) /
          (W.sigmaL * √(n i : ℝ))) 0) K *
          (if ∀ j ≤ ⌊(n i : ℝ) * (t (Fin.last k) : ℝ)⌋₊,
            0 ≤ (x i : ℤ) + Lsum Lstep j ζ then 1 else 0)) ∂W.lawN) =
      ∫ ζ, Fn G indNonneg K (gridPar W (n i) (x i) t, polyDiffusive W (n i) ζ) ∂W.lawN := by
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ (Fn_poly_eq W hi _ t G K ζ).symm)
  refine Tendsto.congr' (hmid.mono fun i hi ↦ hi.symm) ?_
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hlowlim) (δ / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hup) (δ / 2) (by positivity)
  set N := max N₁ N₂ with hN
  have h1 := hN₁ N (le_max_left _ _)
  have h2 := hN₂ N (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hlowi := tendsto_integral_Fn hXZ hG hGb (continuous_phiLow N) (phiLow_nonneg N)
    (phiLow_le_one N) hK _ _ hθ
  have hupi := tendsto_integral_Fn hXZ hG hGb (continuous_phiUp N) (phiUp_nonneg N)
    (phiUp_le_one N) hK _ _ hθ
  obtain h3 := (Metric.tendsto_nhds.1 hlowi) (δ / 2) (by positivity)
  obtain h4 := (Metric.tendsto_nhds.1 hupi) (δ / 2) (by positivity)
  filter_upwards [h3, h4] with i hi3 hi4
  rw [Real.dist_eq, abs_lt] at hi3 hi4 ⊢
  -- integrability for monotonicity
  have hXm : Measurable (polyDiffusive W (n i)) := measurable_polyDiffusive W (n i)
  have hint : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ m, 0 ≤ φ m) → (∀ m, φ m ≤ 1) →
      Integrable (fun ζ ↦ Fn G φ K (gridPar W (n i) (x i) t, polyDiffusive W (n i) ζ)) W.lawN :=
    fun φ hφ h0 h1 ↦ Integrable.of_bound
      (measurable_Fn_comp hG hφ K _ hXm).aestronglyMeasurable (C * K)
      (Filter.Eventually.of_forall fun ζ ↦ by
        rw [Real.norm_eq_abs]; exact hbd φ h0 h1 _)
  have hlo : ∫ ζ, Fn G (phiLow N) K (gridPar W (n i) (x i) t, polyDiffusive W (n i) ζ) ∂W.lawN ≤
      ∫ ζ, Fn G indNonneg K (gridPar W (n i) (x i) t, polyDiffusive W (n i) ζ) ∂W.lawN := by
    refine integral_mono (hint _ (continuous_phiLow N).measurable (phiLow_nonneg N)
      (phiLow_le_one N)) (hint _ measurable_indNonneg ?_ ?_) fun ζ ↦
      Fn_mono hG0 (phiLow_le_indNonneg N) hK _
    · intro m; unfold indNonneg; split_ifs <;> norm_num
    · intro m; unfold indNonneg; split_ifs <;> norm_num
  have hhi : ∫ ζ, Fn G indNonneg K (gridPar W (n i) (x i) t, polyDiffusive W (n i) ζ) ∂W.lawN ≤
      ∫ ζ, Fn G (phiUp N) K (gridPar W (n i) (x i) t, polyDiffusive W (n i) ζ) ∂W.lawN := by
    refine integral_mono (hint _ measurable_indNonneg ?_ ?_) (hint _ (continuous_phiUp N).measurable
      (phiUp_nonneg N) (phiUp_le_one N)) fun ζ ↦ Fn_mono hG0 (indNonneg_le_phiUp N) hK _
    · intro m; unfold indNonneg; split_ifs <;> norm_num
    · intro m; unfold indNonneg; split_ifs <;> norm_num
  constructor <;> linarith [hi3.1, hi3.2, hi4.1, hi4.2, h1.1, h1.2, h2.1, h2.2]

end BipolarBusemann.Internal.Walk
