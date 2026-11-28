module

public import BipolarBusemann.Internal.Walk.CondIdentStep
public import BipolarBusemann.Infrastructure.Walk.Cond.TightMarkovReal
public import BipolarBusemann.Infrastructure.Walk.Cond.IdentOsc

/-!
# Step V5: the Markov estimate at the knot `m/n` (packet IP5)

* `integral_poly_markov`: `E^_0 F(X_n(m/n + τⱼ)) = E^_0 [ ∫ F(c + X_n'(τⱼ)) dP̂_{L̂_m}(ξ) ]` with
  `c = (L̂_m/(σ_L √n), R̂_m/(σ_R √n))`, from the Markov property at time `m`
  (`integral_Phat_shift_joint`) and the dictionary `polyDiffusive_add_shift`;
* `markov_estimate`: if the inner integral is within `θ₁` of `Ψ(τ, y, r)` for levels in
  `[a, κ]`, offsets `|r| ≤ κ`, and `Ψ` is within `θ₁` of `Ψ₀` near `0`, then
  `|E^_0 F(X_n(m/n + τⱼ)) - Ψ₀| ≤ 2 θ₁ + 2 C (P̂₀[L̂_m < x₀] + P̂₀[S])`.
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

/-- The position `(L_m, R_m)` rescaled. -/
def posVec (n m : ℕ) (ω : ℕ → Step) : ℝ × ℝ :=
  (((Lsum Lstep m ω : ℤ) : ℝ) / (W.sigmaL * √(n : ℝ)), ((Lsum Rstep m ω : ℤ) : ℝ) / (W.sigmaR * √(n : ℝ)))

theorem measurable_posVec (n m : ℕ) : Measurable (posVec W n m) := by
  unfold posVec
  have hL : Measurable fun ω : ℕ → Step => ((Lsum Lstep m ω : ℤ) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_Lsum Lstep m)
  have hR : Measurable fun ω : ℕ → Step => ((Lsum Rstep m ω : ℤ) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_Lsum Rstep m)
  exact (hL.div_const _).prodMk (hR.div_const _)

theorem polyDiffusive_add_shift {n : ℕ} (hn : 0 < n) (m : ℕ) (ζ : ℕ → Step) (s : ℝ≥0) :
    polyDiffusive W n ζ (polyKnot n m + s) =
      posVec W n m ζ + polyDiffusive W n (shiftN m ζ) s := by
  have h := polyWalk_shift W hn m ζ (u := polyKnot n m + s) le_self_add
  rw [add_tsub_cancel_left] at h
  have hk : polyWalk (normStepX W) (normStepY W) n ζ (polyKnot n m) = posVec W n m ζ :=
    polyDiffusive_knot W hn m ζ
  have : polyWalk (normStepX W) (normStepY W) n ζ (polyKnot n m + s) =
      polyWalk (normStepX W) (normStepY W) n (shiftN m ζ) s + posVec W n m ζ := by
    rw [h, hk]; abel
  show polyWalk (normStepX W) (normStepY W) n ζ (polyKnot n m + s) = _
  rw [this]; exact add_comm _ _

/-- **Markov decomposition of the polygonal functional at the knot `m/n`.** -/
theorem integral_poly_markov {n : ℕ} (hn : 0 < n) (m : ℕ) {k : ℕ} {F : (Fin k → ℝ × ℝ) → ℝ}
    (hF : Continuous F) {C : ℝ} (hC0 : 0 ≤ C) (hFC : ∀ z, |F z| ≤ C) (τ : Fin k → ℝ≥0) :
    ∫ ζ, F (fun j => polyDiffusive W n ζ (polyKnot n m + τ j)) ∂(Phat W.nu Lstep 0) =
      ∫ ζ, (∫ ξ, F (fun j => posVec W n m ζ + polyDiffusive W n ξ (τ j))
        ∂(Phat W.nu Lstep (lev Lstep 0 m ζ))) ∂(Phat W.nu Lstep 0) := by
  have e : ∀ ζ, F (fun j => polyDiffusive W n ζ (polyKnot n m + τ j)) =
      (fun ω ξ => F (fun j => posVec W n m ω + polyDiffusive W n ξ (τ j))) ζ (shiftN m ζ) := by
    intro ζ
    simp only
    congr 1; funext j
    exact polyDiffusive_add_shift W hn m ζ (τ j)
  simp_rw [e]
  refine integral_Phat_shift_joint (q := W.nu) (lstep := Lstep) 0 m
    (Φ := fun ω ξ => F (fun j => posVec W n m ω + polyDiffusive W n ξ (τ j))) (C := C) ?_ hC0 (fun _ _ => hFC _) ?_
  · -- joint measurability
    refine hF.measurable.comp (measurable_pi_iff.2 fun j => ?_)
    have h1 : Measurable fun p : (ℕ → Step) × (ℕ → Step) => posVec W n m p.1 :=
      (measurable_posVec W n m).comp measurable_fst
    have h2 : Measurable fun p : (ℕ → Step) × (ℕ → Step) => polyDiffusive W n p.2 (τ j) :=
      ((ContinuousMap.measurable_eval (τ j)).comp (measurable_polyDiffusive W n)).comp measurable_snd
    exact h1.add h2
  · intro ω ω' h ξ
    have : posVec W n m ω = posVec W n m ω' := by
      unfold posVec
      rw [Lsum_congr le_rfl h, Lsum_congr le_rfl h]
    simp only [this]

/-- A bounded measurable function that is `ε₁`-close to a constant on a set `G` has integral within
`ε₁ + 2 C μ(Gᶜ)` of that constant. -/
theorem abs_integral_sub_const_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Θ : Ω → ℝ} (hΘ : Measurable Θ) {C : ℝ} (hΘC : ∀ ω, |Θ ω| ≤ C)
    {c : ℝ} (hc : |c| ≤ C) {G : Set Ω} (hG : MeasurableSet G) {ε₁ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hGc : ∀ ω ∈ G, |Θ ω - c| ≤ ε₁) :
    |∫ ω, Θ ω ∂μ - c| ≤ ε₁ + 2 * C * (μ Gᶜ).toReal := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc)
  have hint : Integrable Θ μ :=
    Integrable.of_bound hΘ.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hΘC ω)
  have hpt : ∀ ω, |Θ ω - c| ≤ ε₁ + 2 * C * Gᶜ.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases h : ω ∈ G
    · have hnot : ω ∉ Gᶜ := fun h' => h' h
      rw [Set.indicator_of_notMem hnot]
      simpa using hGc ω h
    · rw [Set.indicator_of_mem (show ω ∈ Gᶜ from h)]
      calc |Θ ω - c| ≤ |Θ ω| + |c| := abs_sub _ _
        _ ≤ _ := by nlinarith [hΘC ω]
  have e1 : ∫ ω, Gᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ = (μ Gᶜ).toReal := by
    rw [integral_indicator_const _ hG.compl]; simp [Measure.real]
  have hI2 : Integrable (fun ω => ε₁ + 2 * C * Gᶜ.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hG.compl).const_mul _)
  have e2 : ∫ ω, (ε₁ + 2 * C * Gᶜ.indicator (fun _ => (1 : ℝ)) ω) ∂μ =
      ε₁ + 2 * C * (μ Gᶜ).toReal := by
    rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hG.compl).const_mul _),
      integral_const_mul (2 * C), e1]
    simp
  have : ∫ ω, Θ ω ∂μ - c = ∫ ω, (Θ ω - c) ∂μ := by
    rw [integral_sub hint (integrable_const c)]; simp
  rw [this]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← e2]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hI2
    (Filter.Eventually.of_forall hpt)

open BipolarBusemann.Infrastructure.Brownian (besProcess axisVec)

/-- **Markov estimate at the knot `m/n`.** -/
theorem markov_estimate {n : ℕ} (hn : 0 < n) (m x₀ : ℕ) (hx₀ : 1 ≤ x₀) {k : ℕ}
    {F : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hF : Continuous F) {C : ℝ} (hC0 : 0 ≤ C)
    (hFC : ∀ z, |F z| ≤ C) (τ : Fin (k + 1) → ℝ≥0) {κ θ₁ ay Ψ₀ : ℝ}
    {Ψ : ℝ → ℝ → ℝ} (hΨC : |Ψ₀| ≤ C) (hθ₁ : 0 ≤ θ₁)
    (hstep : ∀ x : ℕ, ay ≤ (x : ℝ) / (W.sigmaL * √(n : ℝ)) → (x : ℝ) / (W.sigmaL * √(n : ℝ)) ≤ κ →
      ∀ r : ℝ, |r| ≤ κ →
      |∫ ξ, F (fun j => ((x : ℝ) / (W.sigmaL * √(n : ℝ)), r) + polyDiffusive W n ξ (τ j))
            ∂(Phat W.nu Lstep x) - Ψ ((x : ℝ) / (W.sigmaL * √(n : ℝ))) r| ≤ θ₁)
    (hΨ : ∀ y r : ℝ, |y| ≤ κ → |r| ≤ κ → |Ψ y r - Ψ₀| ≤ θ₁)
    (hxy : ay * (W.sigmaL * √(n : ℝ)) ≤ x₀)
    {S : Set (ℕ → Step)} (hSm : MeasurableSet S)
    (hS : ∀ ζ, ζ ∉ S → dist (posVec W n m ζ) 0 ≤ κ) :
    |∫ ζ, F (fun j => polyDiffusive W n ζ (polyKnot n m + τ j)) ∂(Phat W.nu Lstep 0) - Ψ₀| ≤
      2 * θ₁ + 2 * C * ((Phat W.nu Lstep 0 {ζ | lev Lstep 0 m ζ < x₀}).toReal +
        (Phat W.nu Lstep 0 S).toReal) := by
  have hσL := sigmaL_pos W
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hnR
  rw [integral_poly_markov W hn m hF hC0 hFC τ]
  set Φ : (ℕ → Step) → (ℕ → Step) → ℝ := fun ω ξ =>
    F (fun j => posVec W n m ω + polyDiffusive W n ξ (τ j)) with hΦ
  have hΦm : Measurable (Function.uncurry Φ) := by
    refine hF.measurable.comp (measurable_pi_iff.2 fun j => ?_)
    have h1 : Measurable fun p : (ℕ → Step) × (ℕ → Step) => posVec W n m p.1 :=
      (measurable_posVec W n m).comp measurable_fst
    have h2 : Measurable fun p : (ℕ → Step) × (ℕ → Step) => polyDiffusive W n p.2 (τ j) :=
      ((ContinuousMap.measurable_eval (τ j)).comp (measurable_polyDiffusive W n)).comp measurable_snd
    exact h1.add h2
  set Θ : (ℕ → Step) → ℝ := fun ω => ∫ ξ, Φ ω ξ ∂(Phat W.nu Lstep (lev Lstep 0 m ω)) with hΘ
  have hΘm : Measurable Θ := measurable_integral_Phat_lev (q := W.nu) (lstep := Lstep) 0 m hΦm
  have hΘC : ∀ ω, |Θ ω| ≤ C := fun ω => by
    have := norm_integral_le_of_norm_le_const (μ := Phat W.nu Lstep (lev Lstep 0 m ω))
      (f := fun ξ => Φ ω ξ) (C := C) (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs]; exact hFC _)
    simpa using this
  have hGm : MeasurableSet ({ζ : ℕ → Step | x₀ ≤ lev Lstep 0 m ζ} ∩ Sᶜ) :=
    (measurable_lev_set x₀ m).inter hSm.compl
  have hmain := abs_integral_sub_const_le (μ := Phat W.nu Lstep 0) hΘm hΘC hΨC hGm
    (ε₁ := 2 * θ₁) (by positivity) (fun ω hω => ?_)
  · refine hmain.trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsub : ({ζ : ℕ → Step | x₀ ≤ lev Lstep 0 m ζ} ∩ Sᶜ)ᶜ ⊆
        {ζ | lev Lstep 0 m ζ < x₀} ∪ S := by
      intro ζ hζ
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
      exact hζ ⟨hcon.1, hcon.2⟩
    have h1 : Phat W.nu Lstep 0 (({ζ : ℕ → Step | x₀ ≤ lev Lstep 0 m ζ} ∩ Sᶜ)ᶜ) ≤
        Phat W.nu Lstep 0 {ζ | lev Lstep 0 m ζ < x₀} + Phat W.nu Lstep 0 S :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  · obtain ⟨hlev, hSω⟩ := hω
    have hSω' : ω ∉ S := hSω
    have hd := hS ω hSω'
    rw [Prod.dist_eq] at hd
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero] at hd
    have hy : |(posVec W n m ω).1| ≤ κ := (le_max_left _ _).trans hd
    have hr : |(posVec W n m ω).2| ≤ κ := (le_max_right _ _).trans hd
    set x := lev Lstep 0 m ω with hx
    have hx1 : 1 ≤ x := hx₀.trans hlev
    have hxL : ((x : ℤ)) = Lsum Lstep m ω := by
      have : 0 < (((0 : ℕ) : ℤ) + Lsum Lstep m ω) := by
        by_contra hc
        push Not at hc
        have : ((((0 : ℕ) : ℤ) + Lsum Lstep m ω).toNat) = 0 := Int.toNat_of_nonpos hc
        simp only [hx, lev] at hx1
        omega
      have := Int.toNat_of_nonneg this.le
      simpa [hx, lev] using this
    have hyx : (posVec W n m ω).1 = (x : ℝ) / (W.sigmaL * √(n : ℝ)) := by
      unfold posVec
      simp only
      rw [← hxL]; push_cast; rfl
    have hpv : posVec W n m ω = ((x : ℝ) / (W.sigmaL * √(n : ℝ)), (posVec W n m ω).2) :=
      Prod.ext hyx rfl
    have hyge : ay ≤ (x : ℝ) / (W.sigmaL * √(n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact hxy.trans (by exact_mod_cast hlev)
    have hyle : (x : ℝ) / (W.sigmaL * √(n : ℝ)) ≤ κ := by rw [← hyx]; exact (le_abs_self _).trans hy
    have h1 := hstep x hyge hyle (posVec W n m ω).2 hr
    have h2 := hΨ ((x : ℝ) / (W.sigmaL * √(n : ℝ))) (posVec W n m ω).2 (by rw [← hyx]; exact hy) hr
    have e : Θ ω = ∫ ξ, F (fun j => ((x : ℝ) / (W.sigmaL * √(n : ℝ)), (posVec W n m ω).2) +
        polyDiffusive W n ξ (τ j)) ∂(Phat W.nu Lstep x) := by
      simp only [hΘ, hΦ]
      rw [← hpv]
    rw [e]
    calc _ ≤ _ + _ := abs_sub_le _ (Ψ ((x : ℝ) / (W.sigmaL * √(n : ℝ))) (posVec W n m ω).2) _
      _ ≤ θ₁ + θ₁ := add_le_add h1 h2
      _ = 2 * θ₁ := by ring

end BipolarBusemann.Internal.Walk
