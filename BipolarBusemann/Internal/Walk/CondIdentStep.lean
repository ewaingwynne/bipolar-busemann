module

public import BipolarBusemann.Internal.Walk.CondTightMain
public import BipolarBusemann.Internal.Walk.CondIdentLimit
public import BipolarBusemann.Infrastructure.Walk.Cond.IdentOsc

/-!
# Step V5, one-step uniform convergence from the start level (packet IP5)

* `condWalk_eq_poly`, `dist_polyKnot_floor`: the step value `condWalk` is the polygon at the knot
  `⌊n s⌋/n`, at distance `≤ 1/n` from `s`;
* `step_osc`: the polygon and step functionals agree up to `L ε' + 2 C η` under `P̂ₓ`, from levels
  `x ≥ a σ_L √n`, by the oscillation bound `exists_delta_osc_Phat`;
* `step_unif`: combining with the locally uniform V3 theorem `condWalk_fdd_locUnif` (at finitely many
  offsets `r`), for `n` large, uniformly in `x/(σ_L √n) ∈ [a, M]` and `|r| ≤ R`,
  `|E^_x F((y, r) + X_n(τⱼ))ⱼ - Ψ(τ, y, r)| ≤ θ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.Donsker BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond
  BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

theorem polyDiffusive_knot {n : ℕ} (hn : 0 < n) (N : ℕ) (ζ : ℕ → Step) :
    polyDiffusive W n ζ (polyKnot n N) =
      (((Lsum Lstep N ζ : ℤ) : ℝ) / (W.sigmaL * √(n : ℝ)),
        ((Lsum Rstep N ζ : ℤ) : ℝ) / (W.sigmaR * √(n : ℝ))) := by
  have := pathAt_polyDiffusive_knot W hn N ζ
  exact this

theorem condWalk_eq_poly {n : ℕ} (hn : 0 < n) (x : ℕ) (ζ : ℕ → Step) (s : ℝ≥0) :
    condWalk W n x ζ s = ((x : ℝ) / (W.sigmaL * √(n : ℝ)), 0) +
      polyDiffusive W n ζ (polyKnot n ⌊(n : ℝ) * (s : ℝ)⌋₊) := by
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  rw [polyDiffusive_knot W hn, condWalk, floor_nnreal_mul]
  ext
  · simp only [Prod.fst_add]; field_simp
  · simp

theorem dist_polyKnot_floor {n : ℕ} (hn : 0 < n) (s : ℝ≥0) :
    dist s (polyKnot n ⌊(n : ℝ) * (s : ℝ)⌋₊) ≤ 1 / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) * (s : ℝ) := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((n : ℝ) * (s : ℝ))
  rw [NNReal.dist_eq, coe_polyKnot]
  have e1 : (⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / n ≤ s := by rw [div_le_iff₀ hnpos]; linarith
  have e2 : (s : ℝ) - (⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / n ≤ 1 / n := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnpos]
    have : (s : ℝ) * n = n * s := mul_comm _ _
    linarith
  rw [abs_of_nonneg (by linarith)]
  exact e2

theorem lipschitzWith_comp_add {k : ℕ} {F : (Fin k → ℝ × ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (c : ℝ × ℝ) : LipschitzWith L fun z : Fin k → ℝ × ℝ => F (fun j => c + z j) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  refine (hF.dist_le_mul _ _).trans (le_of_eq ?_)
  congr 1
  simp [dist_pi_def, dist_add_left]

theorem abs_integral_shift_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {F : (Fin k → ℝ × ℝ) → ℝ} {L : ℝ≥0}
    (hFL : LipschitzWith L F) {C : ℝ} (hFC : ∀ z, |F z| ≤ C) (U : Ω → Fin k → ℝ × ℝ)
    (hU : Measurable U) (r r' : ℝ) :
    |∫ ω, F (fun j => U ω j + (0, r)) ∂μ - ∫ ω, F (fun j => U ω j + (0, r')) ∂μ| ≤ L * |r - r'| := by
  have hint : ∀ r : ℝ, Integrable (fun ω => F (fun j => U ω j + (0, r))) μ := fun r =>
    Integrable.of_bound (hFL.continuous.measurable.comp (measurable_pi_iff.2 fun j =>
      ((measurable_pi_apply j).comp hU).add_const _)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hFC _)
  rw [← integral_sub (hint r) (hint r')]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |F (fun j => U ω j + (0, r)) - F (fun j => U ω j + (0, r'))| ∂μ
      ≤ ∫ _ω, (L : ℝ) * |r - r'| ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
        have h1 := hFL.dist_le_mul (fun j => U ω j + (0, r)) (fun j => U ω j + (0, r'))
        rw [Real.dist_eq] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (dist_pi_le_iff (abs_nonneg _)).2 fun j => ?_
        rw [Prod.dist_eq]
        simp [Real.dist_eq]
    _ = L * |r - r'| := by simp

theorem polyKnot_floor_le {n : ℕ} (hn : 0 < n) (s : ℝ≥0) :
    polyKnot n ⌊(n : ℝ) * (s : ℝ)⌋₊ ≤ s := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) * (s : ℝ) := by positivity
  have h1 := Nat.floor_le h0
  rw [← NNReal.coe_le_coe, coe_polyKnot, div_le_iff₀ hnpos]
  linarith

/-- Polygon versus step at the grid times, under `P̂ₓ`, via the oscillation event. -/
theorem step_osc {n : ℕ} (hn : 0 < n) (x : ℕ) {k : ℕ} {F : (Fin k → ℝ × ℝ) → ℝ} {L : ℝ≥0}
    (hFL : LipschitzWith L F) {C : ℝ} (hFC : ∀ z, |F z| ≤ C) (τ : Fin k → ℝ≥0) {N : ℕ}
    (hτN : ∀ j, τ j ≤ N) {δ ε' η : ℝ} (hδ : 1 / (n : ℝ) ≤ δ) (hε' : 0 ≤ ε') (hη : 0 ≤ η)
    (hbad : Phat W.nu Lstep x (polyOsc (normStepX W) (normStepY W) n N δ ε') ≤ ENNReal.ofReal η)
    (r : ℝ) :
    |∫ ξ, F (fun j => ((x : ℝ) / (W.sigmaL * √(n : ℝ)), r) + polyDiffusive W n ξ (τ j))
          ∂(Phat W.nu Lstep x) -
      ∫ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r)) ∂(Phat W.nu Lstep x)| ≤
      L * ε' + 2 * C * η := by
  set y : ℝ := (x : ℝ) / (W.sigmaL * √(n : ℝ)) with hy
  have hF' := lipschitzWith_comp_add hFL (y, r)
  have hFC' : ∀ z : Fin k → ℝ × ℝ, |F (fun j => (y, r) + z j)| ≤ C := fun z => hFC _
  have h := abs_integral_sub_le_of_osc (μ := Phat W.nu Lstep x) (polyDiffusive W n)
    (measurable_polyDiffusive W n) hF' hFC' (N := N) (δ := δ) (ε := ε') (η := η) τ
    (fun j => polyKnot n ⌊(n : ℝ) * (τ j : ℝ)⌋₊) hτN
    (fun j => (polyKnot_floor_le hn (τ j)).trans (hτN j))
    (fun j => (dist_polyKnot_floor hn (τ j)).trans hδ) hbad hε' hη
  have e : ∀ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r)) =
      F (fun j => (y, r) + polyDiffusive W n ξ (polyKnot n ⌊(n : ℝ) * (τ j : ℝ)⌋₊)) := by
    intro ξ
    congr 1
    funext j
    rw [condWalk_eq_poly W hn x ξ (τ j), ← hy]
    ext <;> simp [add_comm, add_left_comm, add_assoc]
  simp_rw [e]
  exact h

open BipolarBusemann.Infrastructure.Brownian (besProcess axisVec)

/-- **One-step uniformity (V3 + oscillation).**  Uniformly over starting levels `x/(σ_L √n) ∈ [a, M]`
and offsets `|r| ≤ R`, the conditioned walk from `x` observed at the grid `τ`, shifted by `(y, r)`, has
the BES(3)/orthogonal-BM expectation `Ψ(τ, y, r)` up to `θ` for large `n`. -/
theorem step_unif {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ j, IsPreBrownianReal (B j) P')
    (hind : iIndepFun (fun j ω t => B j t ω) P') (hm : ∀ j t, Measurable (B j t))
    {k : ℕ} {F : (Fin (k + 1) → ℝ × ℝ) → ℝ} {L : ℝ≥0} (hFL : LipschitzWith L F) {C : ℝ}
    (hFC : ∀ z, |F z| ≤ C) (τ : Fin (k + 1) → ℝ≥0) (hτ : StrictMono τ) (hτ0 : ∀ i, 0 < τ i)
    {a M R : ℝ} (ha : 0 < a) {θ : ℝ} (hθ : 0 < θ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : ℕ, a ≤ (x : ℝ) / (W.sigmaL * √(n : ℝ)) →
      (x : ℝ) / (W.sigmaL * √(n : ℝ)) ≤ M → ∀ r : ℝ, |r| ≤ R →
      |∫ ξ, F (fun j => ((x : ℝ) / (W.sigmaL * √(n : ℝ)), r) + polyDiffusive W n ξ (τ j))
            ∂(Phat W.nu Lstep x) - condLimitPsi W.rho P' B F τ ((x : ℝ) / (W.sigmaL * √(n : ℝ))) r|
        ≤ θ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hFC 0)
  have hσL := sigmaL_pos W
  set ε' : ℝ := θ / (4 * ((L : ℝ) + 1)) with hε'
  set η : ℝ := θ / (8 * (C + 1)) with hη
  set h : ℝ := θ / (8 * ((L : ℝ) + 1)) with hh
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hε'0 : 0 < ε' := by positivity
  have hη0 : 0 < η := by positivity
  have hh0 : 0 < h := by positivity
  have hLε : (L : ℝ) * ε' ≤ θ / 4 := by
    rw [hε']; rw [mul_div_assoc']; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2Cη : 2 * C * η ≤ θ / 4 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hLh : (L : ℝ) * h ≤ θ / 8 := by
    rw [hh, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  -- oscillation
  set N : ℕ := ⌈(τ (Fin.last k) : ℝ)⌉₊ with hN
  have hτN : ∀ j, τ j ≤ N := fun j => by
    have h1 : τ j ≤ τ (Fin.last k) := hτ.monotone (Fin.le_last j)
    have h2 : (τ (Fin.last k) : ℝ) ≤ N := Nat.le_ceil _
    exact_mod_cast (NNReal.coe_le_coe.2 h1).trans h2
  obtain ⟨δ, hδ, hosc⟩ := exists_delta_osc_Phat W (mul_pos ha hσL) N hε'0 hη0
  -- the net in `r`
  obtain ⟨T, hTsub, hTfin, hTcover⟩ := (isCompact_Icc (a := -R) (b := R)).finite_cover_balls hh0
  -- V3 at the net points
  have hK : IsCompact (Set.Icc a M) := isCompact_Icc
  have hKpos : ∀ y ∈ Set.Icc a M, 0 < y := fun y hy => lt_of_lt_of_le ha hy.1
  have hnet : ∀ r₀ ∈ T, ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, (x : ℝ) / (W.sigmaL * √(n : ℝ)) ∈ Set.Icc a M →
      |∫ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r₀)) ∂(Phat W.nu Lstep x) -
        condLimitPsi W.rho P' B F τ ((x : ℝ) / (W.sigmaL * √(n : ℝ))) r₀| < θ / 8 := by
    intro r₀ _
    have hG : Continuous fun z : Fin (k + 1) → ℝ × ℝ => F (fun j => ((z j).1, (z j).2 + r₀)) :=
      hFL.continuous.comp (continuous_pi fun j => (continuous_fst.comp (continuous_apply j)).prodMk
        ((continuous_snd.comp (continuous_apply j)).add continuous_const))
    obtain ⟨n₀, hn₀⟩ := condWalk_fdd_locUnif W B hB hind hm τ hτ hτ0 hG (C := C)
      (fun z => hFC _) hK hKpos (θ / 8) (by positivity)
    filter_upwards [eventually_ge_atTop n₀] with n hn x hx
    have := hn₀ n hn x hx
    rw [condLimitPsi_eq_fdd]
    have e : ∀ ξ : ℕ → Step, F (fun j => condWalk W n x ξ (τ j) + (0, r₀)) =
        F (fun j => ((condWalk W n x ξ (τ j)).1, (condWalk W n x ξ (τ j)).2 + r₀)) := by
      intro ξ; congr 1; funext j; ext <;> simp
    simp_rw [e]
    exact this
  have hnetall : ∀ᶠ n : ℕ in atTop, ∀ r₀ ∈ T, ∀ x : ℕ,
      (x : ℝ) / (W.sigmaL * √(n : ℝ)) ∈ Set.Icc a M →
      |∫ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r₀)) ∂(Phat W.nu Lstep x) -
        condLimitPsi W.rho P' B F τ ((x : ℝ) / (W.sigmaL * √(n : ℝ))) r₀| < θ / 8 :=
    (hTfin.eventually_all).2 hnet
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hnetall
  refine ⟨max n₁ (⌈1 / δ⌉₊ + 1), fun n hn x hxa hxM r hr => ?_⟩
  have hn1 : n ≥ n₁ := le_trans (le_max_left _ _) hn
  have hn2 : n ≥ ⌈1 / δ⌉₊ + 1 := le_trans (le_max_right _ _) hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hnR
  set y : ℝ := (x : ℝ) / (W.sigmaL * √(n : ℝ)) with hy
  have hδn : 1 / (n : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ n := by
      have := Nat.le_ceil (1 / δ)
      have h2 : ((⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
      push_cast at h2; linarith
    rw [div_le_iff₀ hnR]
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hxlevel : (a * W.sigmaL) * √(n : ℝ) ≤ x := by
    have h1 : a * (W.sigmaL * √(n : ℝ)) ≤ x := by
      have := (le_div_iff₀ (by positivity : 0 < W.sigmaL * √(n : ℝ))).1 hxa
      exact this
    linarith
  have hbad := hosc n x hxlevel
  obtain ⟨r₀, hr₀T, hrr₀⟩ : ∃ r₀ ∈ T, r ∈ Metric.ball r₀ h := by
    have := hTcover (abs_le.1 hr |> fun h' => (⟨h'.1, h'.2⟩ : r ∈ Set.Icc (-R) R))
    simpa using this
  have hrr : |r - r₀| ≤ h := by
    have := Metric.mem_ball.1 hrr₀
    rw [Real.dist_eq] at this; exact this.le
  have h1 := step_osc W hnpos x hFL hFC τ hτN hδn hε'0.le hη0.le hbad r
  have h2 := abs_integral_shift_sub_le (μ := Phat W.nu Lstep x) hFL hFC
    (fun ξ j => condWalk W n x ξ (τ j)) (measurable_condWalkVec W n x τ) r r₀
  have h3 := hn₁ n hn1 r₀ hr₀T x ⟨hxa, hxM⟩
  -- Lipschitz dependence of `Ψ` on `r`
  have hA : ∀ j, Measurable fun ω' ↦ besProcess (fun i : Fin 3 ↦ B i.castSucc) y (τ j) ω' := by
    intro j
    show Measurable fun ω' ↦ Real.sqrt (∑ i : Fin 3, (axisVec y i + B i.castSucc (τ j) ω') ^ 2)
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
      (((hm _ _).const_add _).pow_const 2))
  have hU : Measurable fun ω' (j : Fin (k + 1)) => (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (τ j) ω',
      W.rho * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (τ j) ω' - y) +
        Real.sqrt (1 - W.rho ^ 2) * B 3 (τ j) ω') :=
    measurable_pi_iff.2 fun j => (hA j).prodMk ((((hA j).sub_const y).const_mul W.rho).add
      ((hm 3 _).const_mul _))
  have hΨ : ∀ r' : ℝ, condLimitPsi W.rho P' B F τ y r' =
      ∫ ω', F (fun j => (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (τ j) ω',
        W.rho * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (τ j) ω' - y) +
          Real.sqrt (1 - W.rho ^ 2) * B 3 (τ j) ω') + (0, r')) ∂P' := by
    intro r'
    unfold condLimitPsi
    congr 1; funext ω'; congr 1; funext j
    ext <;> simp <;> ring
  have h4 := abs_integral_shift_sub_le (μ := P') hFL hFC _ hU r₀ r
  rw [← hΨ, ← hΨ] at h4
  have hLr : (L : ℝ) * |r - r₀| ≤ θ / 8 := (mul_le_mul_of_nonneg_left hrr hL0).trans hLh
  have hLr' : (L : ℝ) * |r₀ - r| ≤ θ / 8 := by rw [abs_sub_comm]; exact hLr
  calc |∫ ξ, F (fun j => (y, r) + polyDiffusive W n ξ (τ j)) ∂(Phat W.nu Lstep x) -
        condLimitPsi W.rho P' B F τ y r|
      ≤ |∫ ξ, F (fun j => (y, r) + polyDiffusive W n ξ (τ j)) ∂(Phat W.nu Lstep x) -
          ∫ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r)) ∂(Phat W.nu Lstep x)| +
        (|∫ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r)) ∂(Phat W.nu Lstep x) -
          ∫ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r₀)) ∂(Phat W.nu Lstep x)| +
        (|∫ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r₀)) ∂(Phat W.nu Lstep x) -
          condLimitPsi W.rho P' B F τ y r₀| + |condLimitPsi W.rho P' B F τ y r₀ -
          condLimitPsi W.rho P' B F τ y r|)) := by
        refine (abs_sub_le _ (∫ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r)) ∂(Phat W.nu Lstep x)) _).trans ?_
        refine add_le_add le_rfl ?_
        refine (abs_sub_le _ (∫ ξ, F (fun j => condWalk W n x ξ (τ j) + (0, r₀)) ∂(Phat W.nu Lstep x)) _).trans ?_
        refine add_le_add le_rfl ?_
        exact abs_sub_le _ (condLimitPsi W.rho P' B F τ y r₀) _
    _ ≤ θ := by linarith

end BipolarBusemann.Internal.Walk
