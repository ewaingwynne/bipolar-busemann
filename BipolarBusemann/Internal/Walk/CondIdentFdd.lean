module

public import BipolarBusemann.Internal.Walk.CondIdentMarkov

/-!
# Step V5: finite-dimensional convergence of the conditioned polygonal walk (packet IP5)

`tendsto_integral_poly_fdd`: for every `L`-Lipschitz bounded `F` of `k + 1` values and every monotone
grid `t` (possibly with zero or repeated times), `E^_0 F(X_n(tⱼ))` converges to
`E F(conditionedLimitPath ρ B (tⱼ))`.

Proof: perturb the grid to the strictly increasing positive `τⱼ = tⱼ + e (j+1)` (`pertGrid`,
oscillation bound `exists_delta_polyOsc_Phat0`), apply the Markov property at the knot `⌊e n⌋/n`
(`markov_estimate`), use the locally uniform V3 convergence from levels `≥ a √n` (`step_unif`),
the start-segment bound (`exists_start_small`, `Phat_lev_lt_small`) and the continuity of the limit
functional `Ψ` at `(t, 0, 0)` (`continuous_condLimitPsi`), where `Ψ(t, 0, 0)` is the expectation of
the frozen `conditionedLimitPath` (`condLimitPsi_zero`).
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

/-- The perturbed strictly increasing positive grid `τⱼ = tⱼ + e (j + 1)`. -/
def pertGrid {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (e : ℝ≥0) : Fin (k + 1) → ℝ≥0 :=
  fun j => t j + e * ((j : ℕ) + 1 : ℕ)

theorem pertGrid_strictMono {k : ℕ} {t : Fin (k + 1) → ℝ≥0} (ht : Monotone t) {e : ℝ≥0}
    (he : 0 < e) : StrictMono (pertGrid t e) := by
  intro i j hij
  unfold pertGrid
  refine add_lt_add_of_le_of_lt (ht hij.le) ?_
  have : ((i : ℕ) + 1 : ℕ) < ((j : ℕ) + 1 : ℕ) := by
    have := Fin.lt_def.1 hij; omega
  exact mul_lt_mul_of_pos_left (by exact_mod_cast this) he

theorem pertGrid_pos {k : ℕ} (t : Fin (k + 1) → ℝ≥0) {e : ℝ≥0} (he : 0 < e) (j : Fin (k + 1)) :
    0 < pertGrid t e j := by
  unfold pertGrid
  exact lt_of_lt_of_le (by positivity) le_add_self

theorem pertGrid_sub_eq {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (e : ℝ≥0) (j : Fin (k + 1)) :
    ((pertGrid t e j : ℝ≥0) : ℝ) - t j = e * (((j : ℕ) : ℝ) + 1) := by
  unfold pertGrid
  push_cast
  ring

theorem pertGrid_sub_le {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (e : ℝ≥0) (j : Fin (k + 1)) :
    ((pertGrid t e j : ℝ≥0) : ℝ) - t j ≤ e * (k + 1) := by
  rw [pertGrid_sub_eq]
  have : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  exact mul_le_mul_of_nonneg_left (by linarith) e.2

theorem posVec_dist_le {n : ℕ} (hn : 0 < n) {κ b : ℝ} (m : ℕ) (hm : (m : ℝ) / n ≤ 2 * b)
    {ζ : ℕ → Step} (h : ∀ u : ℝ≥0, (u : ℝ) ≤ 2 * b → dist (polyDiffusive W n ζ u) 0 ≤ κ) :
    dist (posVec W n m ζ) 0 ≤ κ := by
  have := h (polyKnot n m) (by rw [coe_polyKnot]; exact hm)
  rwa [polyDiffusive_knot W hn m ζ] at this

/-- A measurable cover of the start event with the same measure. -/
theorem exists_measurable_start {n : ℕ} (b κ : ℝ) :
    ∃ S : Set (ℕ → Step), MeasurableSet S ∧
      {ζ : ℕ → Step | ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧ κ < dist (polyDiffusive W n ζ u) 0} ⊆ S ∧
      Phat W.nu Lstep 0 S = Phat W.nu Lstep 0
        {ζ : ℕ → Step | ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧ κ < dist (polyDiffusive W n ζ u) 0} :=
  ⟨toMeasurable _ _, measurableSet_toMeasurable _ _, subset_toMeasurable _ _,
    measure_toMeasurable _⟩

open BipolarBusemann.Infrastructure.Brownian (besProcess axisVec)

theorem shift_grid {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (e kn : ℝ≥0) {δ : ℝ} (hkn : (kn : ℝ) ≤ e)
    (he1 : (e : ℝ) * ((k : ℝ) + 2) ≤ 1) (heδ : (e : ℝ) * ((k : ℝ) + 2) ≤ δ) {N : ℕ}
    (hN : ∀ j, (t j : ℝ) + 1 ≤ N) :
    (∀ j, kn + pertGrid t e j ≤ N) ∧ (∀ j, dist (t j) (kn + pertGrid t e j) ≤ δ) := by
  have hshift : ∀ j, ((kn + pertGrid t e j : ℝ≥0) : ℝ) - t j ≤ e * ((k : ℝ) + 2) := by
    intro j
    have h1 := pertGrid_sub_le t e j
    have h2 : (e : ℝ) * ((k : ℝ) + 1) + e = e * ((k : ℝ) + 2) := by ring
    push_cast
    linarith
  have hnn : ∀ j, (t j : ℝ) ≤ ((kn + pertGrid t e j : ℝ≥0) : ℝ) := by
    intro j
    have := pertGrid_sub_eq t e j
    have h3 : (0 : ℝ) ≤ (pertGrid t e j : ℝ) - t j := by rw [this]; positivity
    push_cast
    have := NNReal.coe_nonneg kn
    linarith
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [← NNReal.coe_le_coe]
    have := hshift j
    have := hN j
    push_cast at *
    linarith
  · rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hnn j])]
    exact (hshift j).trans heδ

/-- Comparison of the walk at the grid `t` and at the shifted grid `m/n + τ`. -/
theorem abs_walk_sub_shifted_le {n : ℕ} (m : ℕ) {k : ℕ} {t : Fin (k + 1) → ℝ≥0}
    {F : (Fin (k + 1) → ℝ × ℝ) → ℝ} {L : ℝ≥0} (hFL : LipschitzWith L F) {C : ℝ}
    (hFC : ∀ z, |F z| ≤ C) (e : ℝ≥0) (hknot : ((polyKnot n m : ℝ≥0) : ℝ) ≤ e) {δ ε η : ℝ}
    (he1 : (e : ℝ) * ((k : ℝ) + 2) ≤ 1) (heδ : (e : ℝ) * ((k : ℝ) + 2) ≤ δ) {N : ℕ}
    (hN : ∀ j, (t j : ℝ) + 1 ≤ N) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hbad : Phat W.nu Lstep 0 (polyOsc (normStepX W) (normStepY W) n N δ ε) ≤ ENNReal.ofReal η) :
    |∫ ζ, F (fun j => polyDiffusive W n ζ (t j)) ∂(Phat W.nu Lstep 0) -
      ∫ ζ, F (fun j => polyDiffusive W n ζ (polyKnot n m + pertGrid t e j))
        ∂(Phat W.nu Lstep 0)| ≤ L * ε + 2 * C * η := by
  obtain ⟨hs', hd⟩ := shift_grid t e (polyKnot n m) hknot he1 heδ hN
  refine abs_integral_sub_le_of_osc (μ := Phat W.nu Lstep 0) (polyDiffusive W n)
    (measurable_polyDiffusive W n) hFL hFC (N := N) (δ := δ) (ε := ε) (η := η) t
    (fun j => polyKnot n m + pertGrid t e j) (fun j => ?_) hs' hd hbad hε hη
  have := hN j
  have h0 : (0 : ℝ) ≤ (t j : ℝ) := NNReal.coe_nonneg _
  exact_mod_cast (by linarith : (t j : ℝ) ≤ N)

theorem fdd_arith {L C θ θ₀ θ₁ ε'' η'' : ℝ} (hL0 : 0 ≤ L) (hC0 : 0 ≤ C) (hθ : 0 < θ)
    (hθ₀ : θ₀ = θ / 2) (hθ₁ : θ₁ = θ₀ / (16 * (C + 1))) (hε'' : ε'' = θ₀ / (4 * (L + 1)))
    (hη'' : η'' = θ₀ / (8 * (C + 1))) :
    (L * ε'' + 2 * C * η'') + (2 * θ₁ + 4 * C * θ₁) < θ := by
  have hθ₀p : 0 < θ₀ := by rw [hθ₀]; positivity
  have h1 : L * ε'' ≤ θ₀ / 4 := by
    rw [hε'', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : 2 * C * η'' ≤ θ₀ / 4 := by
    rw [hη'', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 : 2 * θ₁ ≤ θ₀ / 8 := by
    rw [hθ₁, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h4 : 4 * C * θ₁ ≤ θ₀ / 4 := by
    rw [hθ₁, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [hθ₀] at h1 h2 h3 h4 hθ₀p
  linarith

/-- **V5, estimate for a single `n`.** -/
theorem fdd_at_n {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) {k : ℕ} {t : Fin (k + 1) → ℝ≥0} {F : (Fin (k + 1) → ℝ × ℝ) → ℝ}
    {L : ℝ≥0} (hFL : LipschitzWith L F) {C : ℝ} (hFC : ∀ z, |F z| ≤ C) {Ψ₀ θ₁ κ b δ_osc ε'' η'' e : ℝ}
    (hC0 : 0 ≤ C) (hΨC : |Ψ₀| ≤ C) (hθ₁0 : 0 < θ₁) (hb : 0 < b) (he0 : 0 < e) (heb : e ≤ b)
    (he1 : e ≤ 1 / ((k : ℝ) + 2)) (heδ : e ≤ δ_osc / ((k : ℝ) + 2)) (hε''0 : 0 < ε'')
    (hη''0 : 0 < η'') (N : ℕ) (hN1 : ∀ j, (t j : ℝ) + 1 ≤ N) {a : ℝ} (ha0 : 0 < a)
    (haC : a * persistConst (W.nu.map Lstep) / √e = θ₁ / 2)
    (hΨ : ∀ y r : ℝ, |y| ≤ κ → |r| ≤ κ →
      |condLimitPsi W.rho P' B F (pertGrid t ⟨e, he0.le⟩) y r - Ψ₀| ≤ θ₁)
    {n : ℕ} (hnpos : 0 < n) (hnb : (4 * persistConst (W.nu.map Lstep) / θ₁) ^ 2 ≤ e * n)
    (hstart : Phat W.nu Lstep 0 {ζ : ℕ → Step | ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧
      κ < dist (polyDiffusive W n ζ u) 0} ≤ ENNReal.ofReal θ₁)
    (hosc : Phat W.nu Lstep 0 (polyOsc (normStepX W) (normStepY W) n N δ_osc ε'') ≤
      ENNReal.ofReal η'')
    (hstep : ∀ x : ℕ, a / W.sigmaL ≤ (x : ℝ) / (W.sigmaL * √(n : ℝ)) →
      (x : ℝ) / (W.sigmaL * √(n : ℝ)) ≤ κ → ∀ r : ℝ, |r| ≤ κ →
      |∫ ξ, F (fun j => ((x : ℝ) / (W.sigmaL * √(n : ℝ)), r) +
          polyDiffusive W n ξ (pertGrid t ⟨e, he0.le⟩ j)) ∂(Phat W.nu Lstep x) -
        condLimitPsi W.rho P' B F (pertGrid t ⟨e, he0.le⟩) ((x : ℝ) / (W.sigmaL * √(n : ℝ))) r| ≤
        θ₁) :
    |∫ ζ, F (fun j => polyDiffusive W n ζ (t j)) ∂(Phat W.nu Lstep 0) - Ψ₀| ≤
      (L * ε'' + 2 * C * η'') + (2 * θ₁ + 4 * C * θ₁) := by
  have hσL := sigmaL_pos W
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  set e' : ℝ≥0 := ⟨e, he0.le⟩ with he'
  set τ : Fin (k + 1) → ℝ≥0 := pertGrid t e' with hτdef
  set m : ℕ := ⌊e * n⌋₊ with hm
  set x₀ : ℕ := ⌈a * √(n : ℝ)⌉₊ with hx₀
  have hmle : (m : ℝ) ≤ e * n := Nat.floor_le (by positivity)
  have hmn : (m : ℝ) / n ≤ 2 * b := by
    rw [div_le_iff₀ hnR]; nlinarith
  have hx₀1 : 1 ≤ x₀ := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))
  have hβ₁ := Phat_lev_lt_small W he0 hθ₁0 hnpos haC ha0.le hnb
  obtain ⟨S, hSm, hSsub, hSeq⟩ := exists_measurable_start (n := n) W b κ
  have hβ₂ : (Phat W.nu Lstep 0 S).toReal ≤ θ₁ := by
    rw [hSeq]
    exact ENNReal.toReal_le_of_le_ofReal hθ₁0.le hstart
  have hS : ∀ ζ, ζ ∉ S → dist (posVec W n m ζ) 0 ≤ κ := by
    intro ζ hζ
    refine posVec_dist_le W hnpos m hmn fun u hu => ?_
    by_contra hcon
    exact hζ (hSsub ⟨u, hu, not_le.1 hcon⟩)
  have hxy : a / W.sigmaL * (W.sigmaL * √(n : ℝ)) ≤ x₀ := by
    have : a / W.sigmaL * (W.sigmaL * √(n : ℝ)) = a * √(n : ℝ) := by field_simp
    rw [this]; exact Nat.le_ceil _
  have hmk := markov_estimate W hnpos m x₀ hx₀1 hFL.continuous hC0 hFC τ (κ := κ) (θ₁ := θ₁)
    (ay := a / W.sigmaL) (Ψ₀ := Ψ₀) (Ψ := condLimitPsi W.rho P' B F τ) hΨC hθ₁0.le hstep hΨ hxy hSm hS
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hknot : ((polyKnot n m : ℝ≥0) : ℝ) ≤ e' := by
    rw [coe_polyKnot, div_le_iff₀ hnR]; exact hmle
  have he1' : (e' : ℝ) * ((k : ℝ) + 2) ≤ 1 := by
    calc (e' : ℝ) * ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) * ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right he1 hk2.le
      _ = 1 := by field_simp
  have heδ' : (e' : ℝ) * ((k : ℝ) + 2) ≤ δ_osc := by
    calc (e' : ℝ) * ((k : ℝ) + 2) ≤ δ_osc / ((k : ℝ) + 2) * ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right heδ hk2.le
      _ = δ_osc := by field_simp
  have hcmp := abs_walk_sub_shifted_le W (n := n) m hFL hFC e' hknot he1' heδ' hN1 hε''0.le hη''0.le
    hosc
  have hβ : 2 * C * ((Phat W.nu Lstep 0 {ζ | lev Lstep 0 m ζ < x₀}).toReal +
      (Phat W.nu Lstep 0 S).toReal) ≤ 4 * C * θ₁ := by
    have := mul_le_mul_of_nonneg_left (add_le_add hβ₁ hβ₂) (by positivity : (0 : ℝ) ≤ 2 * C)
    linarith
  calc |∫ ζ, F (fun j => polyDiffusive W n ζ (t j)) ∂(Phat W.nu Lstep 0) - Ψ₀|
      ≤ |∫ ζ, F (fun j => polyDiffusive W n ζ (t j)) ∂(Phat W.nu Lstep 0) -
          ∫ ζ, F (fun j => polyDiffusive W n ζ (polyKnot n m + τ j)) ∂(Phat W.nu Lstep 0)| +
        |∫ ζ, F (fun j => polyDiffusive W n ζ (polyKnot n m + τ j)) ∂(Phat W.nu Lstep 0) - Ψ₀| :=
        abs_sub_le _ _ _
    _ ≤ (L * ε'' + 2 * C * η'') + (2 * θ₁ + 4 * C * θ₁) := by
        have := add_le_add hcmp hmk
        linarith

/-- **V5: finite-dimensional convergence of the conditioned polygonal walk.** -/
theorem tendsto_integral_poly_fdd {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ j, IsPreBrownianReal (B j) P')
    (hind : iIndepFun (fun j ω t => B j t ω) P') (hm : ∀ j t, Measurable (B j t))
    (hcont : ∀ j ω, Continuous fun t => B j t ω) {k : ℕ} {t : Fin (k + 1) → ℝ≥0}
    (ht : Monotone t) {F : (Fin (k + 1) → ℝ × ℝ) → ℝ} {L : ℝ≥0} (hFL : LipschitzWith L F) {C : ℝ}
    (hFC : ∀ z, |F z| ≤ C) :
    Tendsto (fun n : ℕ => ∫ ζ, F (fun j => polyDiffusive W n ζ (t j)) ∂(Phat W.nu Lstep 0)) atTop
      (𝓝 (∫ ω', F (fun j => conditionedLimitPath W.rho B ω' (t j)) ∂P')) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hFC 0)
  have hσL := sigmaL_pos W
  have hC₀ := persistConst_pos (p := W.nu.map Lstep)
  set C₀ := persistConst (W.nu.map Lstep) with hC₀def
  set Ψ₀ : ℝ := ∫ ω', F (fun j => conditionedLimitPath W.rho B ω' (t j)) ∂P' with hΨ₀
  rw [Metric.tendsto_atTop]
  intro θ hθ
  set θ₀ : ℝ := θ / 2 with hθ₀
  set θ₁ : ℝ := θ₀ / (16 * (C + 1)) with hθ₁
  set ε'' : ℝ := θ₀ / (4 * ((L : ℝ) + 1)) with hε''
  set η'' : ℝ := θ₀ / (8 * (C + 1)) with hη''
  have hθ₁0 : 0 < θ₁ := by positivity
  have hε''0 : 0 < ε'' := by positivity
  have hη''0 : 0 < η'' := by positivity
  have hL0 : (0 : ℝ) ≤ L := L.2
  -- (P1) continuity of Ψ at (t, 0, 0)
  have hcontΨ := continuous_condLimitPsi W.rho P' B hm hcont hFL.continuous hFC
  have hΨt : condLimitPsi W.rho P' B F t 0 0 = Ψ₀ := condLimitPsi_zero P' B W.rho F t
  obtain ⟨ρ₁, hρ₁, hρ₁Ψ⟩ := Metric.continuousAt_iff.1
    (hcontΨ.continuousAt (x := ((t, (0 : ℝ), (0 : ℝ)) : (Fin (k + 1) → ℝ≥0) × ℝ × ℝ))) θ₁ hθ₁0
  have hΨclose : ∀ (τ : Fin (k + 1) → ℝ≥0) (y r : ℝ), dist τ t < ρ₁ → |y| < ρ₁ → |r| < ρ₁ →
      |condLimitPsi W.rho P' B F τ y r - Ψ₀| < θ₁ := by
    intro τ y r h1 h2 h3
    have := hρ₁Ψ (x := (τ, y, r)) (by
      rw [Prod.dist_eq, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero, Prod.fst_zero, Prod.snd_zero]
      exact max_lt h1 (max_lt h2 h3))
    rw [Real.dist_eq] at this
    simpa [hΨt] using this
  set κ : ℝ := ρ₁ / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  -- start segment
  obtain ⟨b, hb, n_s, hstart⟩ := exists_start_small W hκ0 hθ₁0
  -- oscillation of the walk from `0`
  set N : ℕ := ⌈(t (Fin.last k) : ℝ)⌉₊ + 1 with hN
  obtain ⟨δ_osc, hδ, hosc⟩ := exists_delta_polyOsc_Phat0 W N hε''0 hη''0
  -- the Markov time fraction
  set e : ℝ := min (min b (ρ₁ / (2 * ((k : ℝ) + 2)))) (min (δ_osc / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 2)))
    with he
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have he0 : 0 < e := lt_min (lt_min hb (by positivity)) (lt_min (by positivity) (by positivity))
  have heb : e ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have heρ : e ≤ ρ₁ / (2 * ((k : ℝ) + 2)) := (min_le_left _ _).trans (min_le_right _ _)
  have heδ : e ≤ δ_osc / ((k : ℝ) + 2) := (min_le_right _ _).trans (min_le_left _ _)
  have he1 : e ≤ 1 / ((k : ℝ) + 2) := (min_le_right _ _).trans (min_le_right _ _)
  set e' : ℝ≥0 := ⟨e, he0.le⟩ with he'
  have he'0 : 0 < e' := by
    rw [← NNReal.coe_pos]; exact he0
  set τ : Fin (k + 1) → ℝ≥0 := pertGrid t e' with hτdef
  have hτ : StrictMono τ := pertGrid_strictMono ht he'0
  have hτ0 : ∀ j, 0 < τ j := fun j => pertGrid_pos t he'0 j
  have hdist : dist τ t < ρ₁ := by
    rw [dist_pi_lt_iff hρ₁]
    intro j
    rw [NNReal.dist_eq]
    have h1 := pertGrid_sub_le t e' j
    have h2 := pertGrid_sub_eq t e' j
    have h3 : (0 : ℝ) ≤ ((τ j : ℝ≥0) : ℝ) - t j := by rw [hτdef, h2]; positivity
    rw [abs_of_nonneg h3]
    refine lt_of_le_of_lt h1 ?_
    have : (e' : ℝ) = e := rfl
    rw [this]
    calc e * ((k : ℝ) + 1) ≤ ρ₁ / (2 * ((k : ℝ) + 2)) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right heρ (by positivity)
      _ < ρ₁ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  -- level threshold
  have hsqe : 0 < √e := Real.sqrt_pos.2 he0
  set a : ℝ := θ₁ / 2 * √e / C₀ with ha
  have ha0 : 0 < a := by positivity
  have haC : a * C₀ / √e = θ₁ / 2 := by rw [ha]; field_simp
  obtain ⟨n_step, hstepall⟩ := step_unif W B hB hind hm hFL hFC τ hτ hτ0 (a := a / W.sigmaL)
    (M := κ) (R := κ) (by positivity) hθ₁0
  have hΨC : |Ψ₀| ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := P') (f := fun ω' => F (fun j => conditionedLimitPath W.rho B ω' (t j)))
      (C := C) (Filter.Eventually.of_forall fun ω' => by rw [Real.norm_eq_abs]; exact hFC _)
    simpa using this
  refine ⟨max (max n_s n_step) (max (⌈(4 * C₀ / θ₁) ^ 2 / e⌉₊ + 1) 1), fun n hn => ?_⟩
  have hn_s : n ≥ n_s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_step : n ≥ n_step := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_a : n ≥ ⌈(4 * C₀ / θ₁) ^ 2 / e⌉₊ + 1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnb : (4 * C₀ / θ₁) ^ 2 ≤ e * n := by
    have h1 := Nat.le_ceil ((4 * C₀ / θ₁) ^ 2 / e)
    have h2 : ((⌈(4 * C₀ / θ₁) ^ 2 / e⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
    have h3 : (4 * C₀ / θ₁) ^ 2 / e ≤ n := h1.trans h2
    rw [div_le_iff₀ he0] at h3; linarith
  have hN1 : ∀ j, (t j : ℝ) + 1 ≤ N := fun j => by
    have h1 : t j ≤ t (Fin.last k) := ht (Fin.le_last j)
    have h2 : (t (Fin.last k) : ℝ) ≤ ⌈(t (Fin.last k) : ℝ)⌉₊ := Nat.le_ceil _
    rw [hN]; push_cast
    have := NNReal.coe_le_coe.2 h1
    linarith
  have hΨ : ∀ y r : ℝ, |y| ≤ κ → |r| ≤ κ →
      |condLimitPsi W.rho P' B F (pertGrid t e') y r - Ψ₀| ≤ θ₁ :=
    fun y r hy hr => (hΨclose τ y r hdist (lt_of_le_of_lt hy (by rw [hκ]; linarith))
      (lt_of_le_of_lt hr (by rw [hκ]; linarith))).le
  have hfin := fdd_at_n W B hFL hFC (Ψ₀ := Ψ₀) (θ₁ := θ₁) (κ := κ) (b := b) (δ_osc := δ_osc)
    (ε'' := ε'') (η'' := η'') (e := e) hC0 hΨC hθ₁0 hb he0 heb he1 heδ hε''0 hη''0 N hN1 ha0 haC hΨ
    hnpos hnb (hstart n hn_s) (hosc n)
    (fun x h1 h2 r hr => hstepall n hn_step x h1 h2 r hr)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt hfin ?_
  exact fdd_arith hL0 hC0 hθ hθ₀ hθ₁ hε'' hη''

end BipolarBusemann.Internal.Walk
