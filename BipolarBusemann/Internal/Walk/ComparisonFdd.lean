module

public import BipolarBusemann.Internal.Walk.ComparisonMain

/-!
# Step V3, assembly (packet IP3)

* `tendsto_x_atTop`: `x_i → ∞` when `x_i/(σ_L √n_i) → y > 0` and `n_i → ∞`;
* `walk_T1`: the `h`-weighted expectation is `(1/a_i) E[H w⁺ alive]` up to an error that tends to `0`
  (renewal asymptotics F5(e) + second moment);
* `tendsto_condWalk_fdd_nonneg`, `tendsto_condWalk_fdd`: the main theorem of step V3.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology
open BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond
  BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Infrastructure.Brownian (w4Measure besProcess isBrownianReal_w4B)

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

theorem tendsto_x_atTop {ι : Type*} {l : Filter ι} (n x : ι → ℕ) (hn : Tendsto n l atTop) {y : ℝ}
    (hy : 0 < y) (hx : Tendsto (fun i ↦ (x i : ℝ) / (W.sigmaL * √(n i : ℝ))) l (𝓝 y)) :
    Tendsto (fun i ↦ (x i : ℝ)) l atTop := by
  have hL := sigmaL_pos W
  have h1 : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have h2 : Tendsto (fun i ↦ √(n i : ℝ)) l atTop := Real.tendsto_sqrt_atTop.comp h1
  have h3 : Tendsto (fun i ↦ W.sigmaL * √(n i : ℝ)) l atTop := h2.const_mul_atTop hL
  have h4 := hx.pos_mul_atTop hy h3
  refine h4.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  have hsq : (0 : ℝ) < √(n i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hi)
  field_simp

theorem arith_T1 {C c σ y tl ε K' δ a x N n : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hσ : 0 < σ)
    (hy : 0 < y) (htl : 0 ≤ tl) (hn : 0 < n) (hx0 : 0 < x) (hK' : 0 ≤ K') (ha : y / 2 < a)
    (hxsq : x ^ 2 = a ^ 2 * σ ^ 2 * n) (hN0 : 0 ≤ N) (hN : N ≤ n * tl) (hKx : K' / x ≤ ε) (hε0 : 0 < ε)
    (hεδ : C * (1 / c) * (3 * (1 + 2 * tl / y ^ 2) + 1) * ε < δ) :
    C * ((1 / c) * ((2 * ε + K' / x) * (1 + N * σ ^ 2 / (2 * x ^ 2)) + K' / x)) < δ := by
  have hfrac : N * σ ^ 2 / (2 * x ^ 2) ≤ 2 * tl / y ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hxsq]
    have ha2 : y ^ 2 / 4 < a ^ 2 := by nlinarith
    have h1 : N * σ ^ 2 * y ^ 2 ≤ n * tl * σ ^ 2 * y ^ 2 := by
      have := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ σ ^ 2 * y ^ 2)
      nlinarith
    have h2 : n * tl * σ ^ 2 * y ^ 2 ≤ 2 * tl * (2 * (a ^ 2 * σ ^ 2 * n)) := by
      have : 0 ≤ tl * σ ^ 2 * n := by positivity
      nlinarith
    linarith
  have hQb : 1 + N * σ ^ 2 / (2 * x ^ 2) ≤ 1 + 2 * tl / y ^ 2 := by linarith
  have h2eps : 2 * ε + K' / x ≤ 3 * ε := by linarith
  have h1 : (2 * ε + K' / x) * (1 + N * σ ^ 2 / (2 * x ^ 2)) ≤ (3 * ε) * (1 + 2 * tl / y ^ 2) :=
    mul_le_mul h2eps hQb (by positivity) (by positivity)
  have hmid : (2 * ε + K' / x) * (1 + N * σ ^ 2 / (2 * x ^ 2)) + K' / x ≤
      (3 * (1 + 2 * tl / y ^ 2) + 1) * ε := by nlinarith
  calc C * ((1 / c) * ((2 * ε + K' / x) * (1 + N * σ ^ 2 / (2 * x ^ 2)) + K' / x))
      ≤ C * ((1 / c) * ((3 * (1 + 2 * tl / y ^ 2) + 1) * ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity)) hC
    _ = C * (1 / c) * (3 * (1 + 2 * tl / y ^ 2) + 1) * ε := by ring
    _ < δ := hεδ

theorem exists_eps {Mq δ : ℝ} (hMq : 0 ≤ Mq) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ Mq * ε < δ := by
  refine ⟨δ / (2 * (Mq + 1)), by positivity, ?_⟩
  have : Mq * (δ / (2 * (Mq + 1))) = δ * (Mq / (2 * (Mq + 1))) := by ring
  rw [this]
  have : Mq / (2 * (Mq + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-- **`T1`.** The `h`-weighted expectation equals `(1/a_i) E[H w⁺ alive]` up to an error tending to `0`. -/
theorem walk_T1 {ι : Type*} {l : Filter ι} (n x : ι → ℕ) (hn : Tendsto n l atTop) {y : ℝ}
    (hy : 0 < y) (hx : Tendsto (fun i ↦ (x i : ℝ) / (W.sigmaL * √(n i : ℝ))) l (𝓝 y)) {k : ℕ}
    (t : Fin (k + 1) → ℝ≥0) (ht : Monotone t)
    {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C)
    (hG0 : ∀ z, 0 ≤ G z) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, |∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) ∂(Phat W.nu Lstep (x i)) -
      (1 / ((x i : ℝ) / (W.sigmaL * √(n i : ℝ)))) *
        ∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) *
          (max (wgtW W (n i) (x i) ⌊(n i : ℝ) * (t (Fin.last k) : ℝ)⌋₊ ζ) 0 *
            aliveI (x i) ⌊(n i : ℝ) * (t (Fin.last k) : ℝ)⌋₊ ζ) ∂W.lawN| < δ := by
  have hL := sigmaL_pos W
  have hC : 0 ≤ C := (abs_nonneg _).trans (hGb 0)
  have hc0 : 0 < renewalConst (W.nu.map Lstep) := renewalConst_pos
  have htl0 : (0 : ℝ) ≤ ((t (Fin.last k) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hMq0 : 0 ≤ C * (1 / renewalConst (W.nu.map Lstep)) *
      (3 * (1 + 2 * ((t (Fin.last k) : ℝ≥0) : ℝ) / y ^ 2) + 1) := by positivity
  obtain ⟨ε, hε0, hεδ⟩ := exists_eps hMq0 hδ
  obtain ⟨K', hK'⟩ := exists_abs_renewalU_sub_le (p := W.nu.map Lstep) hε0
  have hK'0 : 0 ≤ K' := by
    have := hK' 0
    simp [renewalU_zero] at this
    linarith
  have hxinf := tendsto_x_atTop W n x hn hy hx
  have hev1 : ∀ᶠ i in l, 0 < n i ∧ 1 ≤ x i ∧ K' / ε + 1 ≤ (x i : ℝ) := by
    filter_upwards [hn.eventually_gt_atTop 0, hxinf.eventually_ge_atTop (K' / ε + 1),
      hxinf.eventually_ge_atTop 1] with i h1 h2 h3
    exact ⟨h1, by exact_mod_cast h3, h2⟩
  have hev2 : ∀ᶠ i in l, y / 2 < (x i : ℝ) / (W.sigmaL * √(n i : ℝ)) :=
    hx.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev1, hev2] with i ⟨hn0, hx1, hxK⟩ ha
  have hsq : (0 : ℝ) < √(n i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hx0 : (0 : ℝ) < x i := by exact_mod_cast hx1
  have hHm : Measurable fun ζ : ℕ → Step ↦ G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) :=
    hG.measurable.comp (measurable_condWalkVec W (n i) (x i) t)
  have hHC : ∀ ζ : ℕ → Step, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) ≤ C :=
    fun ζ ↦ (le_abs_self _).trans (hGb _)
  have hbound := abs_integral_densR_sub_le W hn0 hx1 ⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊
    hHm (fun ζ ↦ hG0 _) hHC hε0.le hK'
  rw [integral_Phat_condWalk W (n i) (x i) ht hG hG0]
  refine lt_of_le_of_lt hbound ?_
  have hKx : K' / (x i : ℝ) ≤ ε := by
    rw [div_le_iff₀ hx0]
    have : K' / ε ≤ (x i : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hε0] at this
    nlinarith
  have hNle : ((⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ : ℕ) : ℝ) ≤
      (n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ) := Nat.floor_le (by positivity)
  have hxsq : (x i : ℝ) ^ 2 =
      ((x i : ℝ) / (W.sigmaL * √(n i : ℝ))) ^ 2 * W.sigmaL ^ 2 * (n i : ℝ) := by
    have : (x i : ℝ) = ((x i : ℝ) / (W.sigmaL * √(n i : ℝ))) * (W.sigmaL * √(n i : ℝ)) := by
      field_simp
    conv_lhs => rw [this]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  exact arith_T1 hC hc0 hL hy htl0 (by exact_mod_cast hn0) hx0 hK'0 ha hxsq (Nat.cast_nonneg _) hNle hKx hε0 hεδ

theorem arith_T2 {C y tl δ a r m : ℝ} (hC : 0 ≤ C) (hy : 0 < y) (htl : 0 ≤ tl) (hδ : 0 < δ)
    (ha1 : y / 2 < a) (ha2 : a < 2 * y) (hr0 : 0 ≤ r) (hr : r ≤ tl)
    (hm : 8 * C * (4 * y ^ 2 + tl) / (y * δ) ≤ m) (hm0 : 0 < m) :
    (1 / a) * (C * (a ^ 2 + r) / m) ≤ δ / 4 := by
  have ha0 : 0 < a := by linarith
  rw [div_le_iff₀ (by positivity)] at hm
  have h1 : C * (a ^ 2 + r) ≤ C * (4 * y ^ 2 + tl) := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    nlinarith
  have e : (1 / a) * (C * (a ^ 2 + r) / m) = C * (a ^ 2 + r) / (a * m) := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h2 : δ * y * m ≤ 2 * (δ * a * m) := by
    have : 0 ≤ δ * m := by positivity
    nlinarith
  nlinarith

/-- **V3 for nonnegative test functions.** -/
theorem tendsto_condWalk_fdd_nonneg {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (n x : ι → ℕ) (hn : Tendsto n l atTop) {y : ℝ} (hy : 0 < y)
    (hx : Tendsto (fun i ↦ (x i : ℝ) / (W.sigmaL * √(n i : ℝ))) l (𝓝 y))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ j, IsPreBrownianReal (B j) P')
    (hind : iIndepFun (fun j ω t => B j t ω) P') (hm : ∀ j t, Measurable (B j t))
    {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht : StrictMono t) (ht0 : ∀ i, 0 < t i)
    {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C)
    (hG0 : ∀ z, 0 ≤ G z) :
    Tendsto (fun i ↦ ∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) ∂(Phat W.nu Lstep (x i))) l
      (𝓝 (∫ ω', G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
        W.rho * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' - y) +
          Real.sqrt (1 - W.rho ^ 2) * B 3 (t j) ω')) ∂P')) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hGb 0)
  have htl0 : (0 : ℝ) ≤ ((t (Fin.last k) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hDoob := integral_doob_planar B hB hind hm hy W.rho t ht ht0 hG hG0
  have hlim := tendsto_trunc_limit W (y := y) t hG hGb hG0
  rw [Metric.tendsto_nhds]
  intro δ hδ
  -- choice of the truncation level
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.1 hlim (δ * y / 4) (by positivity)
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (8 * C * (4 * y ^ 2 + ((t (Fin.last k) : ℝ≥0) : ℝ)) / (y * δ))
  set m : ℕ := max (max m₁ m₂) 1 with hmdef
  have hm1 : m₁ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hm2 : (m₂ : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
  have hmpos : (0 : ℝ) < m := by
    have : 1 ≤ m := le_max_right _ _
    exact_mod_cast this
  have hΛm := hm₁ m hm1
  -- the eventual facts
  have hweak := tendsto_integral_alive_trunc W n x hn hy hx t (ht0 _) hG hGb hG0
    (K := (m : ℝ)) (Nat.cast_nonneg m)
  have hq := (tendsto_const_nhds (x := (1 : ℝ)).div hx hy.ne').mul hweak
  have h3 := Metric.tendsto_nhds.1 hq (δ / 4) (by positivity)
  have h1 := walk_T1 W n x hn hy hx t ht.monotone hG hGb hG0 (δ := δ / 4) (by positivity)
  have hev : ∀ᶠ i in l, 0 < n i ∧ 1 ≤ x i := by
    have hxinf := tendsto_x_atTop W n x hn hy hx
    filter_upwards [hn.eventually_gt_atTop 0, hxinf.eventually_ge_atTop 1] with i h1 h2
    exact ⟨h1, by exact_mod_cast h2⟩
  have hev2 : ∀ᶠ i in l, y / 2 < (x i : ℝ) / (W.sigmaL * √(n i : ℝ)) ∧
      (x i : ℝ) / (W.sigmaL * √(n i : ℝ)) < 2 * y :=
    (hx.eventually (lt_mem_nhds (by linarith))).and (hx.eventually (gt_mem_nhds (by linarith)))
  filter_upwards [h1, h3, hev, hev2] with i hi1 hi3 ⟨hn0, hx1⟩ ⟨ha1, ha2⟩
  have hapos : 0 < (x i : ℝ) / (W.sigmaL * √(n i : ℝ)) := by linarith
  have hHm : Measurable fun ζ : ℕ → Step ↦ G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) :=
    hG.measurable.comp (measurable_condWalkVec W (n i) (x i) t)
  have hHC : ∀ ζ : ℕ → Step, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) ≤ C :=
    fun ζ ↦ (le_abs_self _).trans (hGb _)
  obtain ⟨hT0, hT1⟩ := integral_trunc_sub_le W hn0 (x i)
    ⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ hHm (fun ζ ↦ hG0 _) hHC (K := (m : ℝ)) hmpos
  have hr : ((⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ : ℕ) : ℝ) / (n i : ℝ) ≤
      ((t (Fin.last k) : ℝ≥0) : ℝ) := by
    have hn1 : (0 : ℝ) < n i := by exact_mod_cast hn0
    rw [div_le_iff₀ hn1]
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ))
    linarith
  have h2 := arith_T2 hC hy htl0 hδ ha1 ha2 (r := ((⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ : ℕ) : ℝ) /
      (n i : ℝ)) (by positivity) hr (hm₂.trans hm2) hmpos
  have hI3 : dist ((1 / ((x i : ℝ) / (W.sigmaL * √(n i : ℝ)))) *
      ∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) *
        (min (max (wgtW W (n i) (x i) ⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ ζ) 0) (m : ℝ) *
          aliveI (x i) ⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ ζ) ∂W.lawN)
      ((1 / y) * ∫ ω, Fn G indPos (m : ℝ) (limPar y t, planarPath W.rho ω) ∂w4Measure) <
      δ / 4 := hi3
  rw [Real.dist_eq]
  rw [Real.dist_eq] at hI3 hΛm
  have hR : (1 / y) * ∫ ω, Fw G indPos (limPar y t, planarPath W.rho ω) ∂w4Measure =
      ∫ ω', G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
        W.rho * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' - y) +
          Real.sqrt (1 - W.rho ^ 2) * B 3 (t j) ω')) ∂P' := by
    rw [hDoob]; field_simp
  rw [← hR]
  generalize (∫ ω, Fw G indPos (limPar y t, planarPath W.rho ω) ∂w4Measure) = Λ at hR hΛm ⊢
  generalize (∫ ω, Fn G indPos (m : ℝ) (limPar y t, planarPath W.rho ω) ∂w4Measure) = Λm at hI3 hΛm ⊢
  have h4 : |(1 / y) * Λm - (1 / y) * Λ| < δ / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / y)]
    calc 1 / y * |Λm - Λ| < 1 / y * (δ * y / 4) :=
          mul_lt_mul_of_pos_left hΛm (by positivity)
      _ = δ / 4 := by field_simp
  generalize (∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) ∂(Phat W.nu Lstep (x i))) = V at hi1 ⊢
  generalize (∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) *
          (max (wgtW W (n i) (x i) ⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ ζ) 0 *
            aliveI (x i) ⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ ζ) ∂W.lawN) = J at hi1 hT0 hT1
  generalize (∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) *
          (min (max (wgtW W (n i) (x i) ⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ ζ) 0) (m : ℝ) *
            aliveI (x i) ⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ ζ) ∂W.lawN) = I at hI3 hT0 hT1
  have hia : 0 < 1 / ((x i : ℝ) / (W.sigmaL * √(n i : ℝ))) := one_div_pos.2 hapos
  generalize (1 / ((x i : ℝ) / (W.sigmaL * √(n i : ℝ)))) = ia at hi1 hI3 h2 hia
  generalize (C * (((x i : ℝ) / (W.sigmaL * √(n i : ℝ))) ^ 2 +
      ((⌊(n i : ℝ) * ((t (Fin.last k) : ℝ≥0) : ℝ)⌋₊ : ℕ) : ℝ) / (n i : ℝ)) / (m : ℝ)) = Tb at h2 hT1
  rw [abs_lt] at hi1 hI3 h4
  have hJI : ia * J - ia * I ≤ δ / 4 := by
    calc ia * J - ia * I = ia * (J - I) := by ring
      _ ≤ ia * Tb := mul_le_mul_of_nonneg_left hT1 hia.le
      _ ≤ δ / 4 := h2
  have hJI0 : 0 ≤ ia * J - ia * I := by
    rw [← mul_sub]; exact mul_nonneg hia.le hT0
  rw [abs_lt]
  constructor <;> linarith [hi1.1, hi1.2, hI3.1, hI3.2, h4.1, h4.2]

/-- **Step V3 (finite-dimensional convergence of the conditioned walk).**  Let `n_i → ∞` and
`x_i / (σ_L √n_i) → y > 0` along a countably generated filter (in particular for a sequence).  For
every bounded continuous `G` of the values at times `0 < t₀ < ⋯ < t_k`,
`E^_{x_i}[G(condWalk W n_i x_i · (tⱼ))]` converges to `E[G(A^y_{tⱼ}, ρ (A^y_{tⱼ} - y) + √(1-ρ²) B³_{tⱼ})]`,
where `A^y = ‖y e₁ + (B⁰,B¹,B²)‖` is BES(3) from `y` and `B³` is an independent Brownian motion. -/
theorem tendsto_condWalk_fdd {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (n x : ι → ℕ) (hn : Tendsto n l atTop) {y : ℝ} (hy : 0 < y)
    (hx : Tendsto (fun i ↦ (x i : ℝ) / (W.sigmaL * √(n i : ℝ))) l (𝓝 y))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ j, IsPreBrownianReal (B j) P')
    (hind : iIndepFun (fun j ω t => B j t ω) P') (hm : ∀ j t, Measurable (B j t))
    {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht : StrictMono t) (ht0 : ∀ i, 0 < t i)
    {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C) :
    Tendsto (fun i ↦ ∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) ∂(Phat W.nu Lstep (x i))) l
      (𝓝 (∫ ω', G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
        W.rho * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' - y) +
          Real.sqrt (1 - W.rho ^ 2) * B 3 (t j) ω')) ∂P')) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hGb 0)
  have hG'0 : ∀ z, 0 ≤ G z + C := fun z ↦ by have := neg_abs_le (G z); linarith [hGb z]
  have hG'b : ∀ z, |G z + C| ≤ 2 * C := fun z ↦ by
    rw [abs_of_nonneg (hG'0 z)]; have := (le_abs_self (G z)).trans (hGb z); linarith
  have h := tendsto_condWalk_fdd_nonneg W n x hn hy hx B hB hind hm t ht ht0
    (hG.add continuous_const) hG'b hG'0
  have h2 := h.sub_const C
  have hV : ∀ i, (∫ ζ, (G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) + C) ∂(Phat W.nu Lstep (x i))) -
      C = ∫ ζ, G (fun j ↦ condWalk W (n i) (x i) ζ (t j)) ∂(Phat W.nu Lstep (x i)) := by
    intro i
    have hint : Integrable (fun ζ ↦ G (fun j ↦ condWalk W (n i) (x i) ζ (t j)))
        (Phat W.nu Lstep (x i)) :=
      Integrable.of_bound (hG.measurable.comp
        (measurable_condWalkVec W (n i) (x i) t)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun ζ ↦ by rw [Real.norm_eq_abs]; exact hGb _)
    rw [integral_add hint (integrable_const C)]
    simp
  have hA : ∀ j, Measurable fun ω' ↦ besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' := by
    intro j
    show Measurable fun ω' ↦ Real.sqrt (∑ i : Fin 3,
      (BipolarBusemann.Infrastructure.Brownian.axisVec y i + B i.castSucc (t j) ω') ^ 2)
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
      (((hm _ _).const_add _).pow_const 2))
  have hR : (∫ ω', (G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
        W.rho * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' - y) +
          Real.sqrt (1 - W.rho ^ 2) * B 3 (t j) ω')) + C) ∂P') - C =
      ∫ ω', G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
        W.rho * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' - y) +
          Real.sqrt (1 - W.rho ^ 2) * B 3 (t j) ω')) ∂P' := by
    have hint : Integrable (fun ω' ↦ G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
        W.rho * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' - y) +
          Real.sqrt (1 - W.rho ^ 2) * B 3 (t j) ω'))) P' := by
      refine Integrable.of_bound (hG.measurable.comp ?_).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hGb _)
      refine measurable_pi_iff.2 fun j ↦ ?_
      exact (hA j).prodMk ((((hA j).sub_const y).const_mul W.rho).add ((hm 3 _).const_mul _))
    rw [integral_add hint (integrable_const C)]
    simp
  refine Tendsto.congr (fun i ↦ hV i) ?_
  rw [← hR]
  exact h2

end BipolarBusemann.Internal.Walk
