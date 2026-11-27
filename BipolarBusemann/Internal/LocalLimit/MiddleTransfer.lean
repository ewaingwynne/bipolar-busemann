/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Infrastructure.Walk.IIDShift
public import BipolarBusemann.Internal.LocalLimit.MiddleNoExcursion

/-!
# Middle phase of Lemma A.1, step (M5): change of measure from `ν_y` back to `ν`

* `freeEvent q N x`: the event `S(N) = x`, `‖S(j)‖_∞ < q/2` for all `j ≤ N` (measurable, depending
  on the first `N` increments);
* `truncated_transfer`: for `n ≥ n₁`, every `1 ≤ N ≤ n` with `K₁² N ≥ 1` yields `x*` with
  `‖x*‖ ≤ (K₁ + C) √n` and `P_ν[freeEvent] ≥ 1/(40 K₁² n)`.  The proof subtracts the
  no-excursion failure probability (M4) from the pigeonhole mass (M3) under `ν_y`, and uses
  `ν(B_y)^N ≥ 1/2` (M1) and the change-of-measure inequality `infinitePi_cond_le`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory BipolarBusemann BipolarBusemann.Internal.Walk
open BipolarBusemann.Infrastructure.Probability BipolarBusemann.Infrastructure.Arith
open BipolarBusemann.Infrastructure.Walk

namespace BipolarBusemann.Internal.LocalLimit

/-- The free-segment event: `S(N) = x` and `‖S(j)‖ < q/2` for all `j ≤ N`. -/
def freeEvent (q N : ℕ) (x : ℤ × ℤ) : Set (ℕ → Step) :=
  {ζ | ZwalkN ζ N = x ∧ ∀ j ≤ N, ‖ZwalkN ζ j‖ < (q : ℝ) / 2}

theorem measurableSet_freeEvent (q N : ℕ) (x : ℤ × ℤ) : MeasurableSet (freeEvent q N x) := by
  have h1 : MeasurableSet {ζ : ℕ → Step | ZwalkN ζ N = x} :=
    measurableSet_eq_fun (measurable_ZwalkN N) measurable_const
  have h2 : MeasurableSet {ζ : ℕ → Step | ∀ j ≤ N, ‖ZwalkN ζ j‖ < (q : ℝ) / 2} := by
    have : {ζ : ℕ → Step | ∀ j ≤ N, ‖ZwalkN ζ j‖ < (q : ℝ) / 2} =
        ⋂ j ∈ Finset.range (N + 1), (fun ζ : ℕ → Step => ZwalkN ζ j) ⁻¹'
          {z | ‖z‖ < (q : ℝ) / 2} := by
      ext ζ; simp [Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ => (measurable_ZwalkN j) MeasurableSet.of_discrete
  exact h1.inter h2

theorem depsBelow_freeEvent (q N : ℕ) (x : ℤ × ℤ) : DepsBelow N (freeEvent q N x) := by
  intro ω ω' h
  have hZ : ∀ j ≤ N, ZwalkN ω j = ZwalkN ω' j := fun j hj =>
    Finset.sum_congr rfl fun i hi => by rw [h i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)]
  unfold freeEvent
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← hZ N le_rfl]; exact h1, fun j hj => by rw [← hZ j hj]; exact h2 j hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [hZ N le_rfl]; exact h1, fun j hj => by rw [hZ j hj]; exact h2 j hj⟩

open Filter in
/-- **(M5) Change of measure.**  For `n ≥ n₁` and every `1 ≤ N ≤ n` with `K₁² N ≥ 1` there is
`x* ∈ ℤ²`, `‖x*‖ ≤ (K₁ + C) √n`, with
`P_ν[S(N) = x*, max_{j ≤ N} ‖S(j)‖ < q/2] ≥ 1/(40 K₁² n)`. -/
theorem truncated_transfer (W : Weights) {α γ : ℝ} (hw : MiddleWindow W.η α γ) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ N : ℕ, 1 ≤ N → N ≤ n → 1 ≤ K1 W ^ 2 * N →
      ∃ x : ℤ × ℤ, ‖x‖ ≤ (K1 W + driftC W) * Real.sqrt n ∧
        ENNReal.ofReal (1 / (40 * (K1 W ^ 2 * n))) ≤ W.lawN (freeEvent (qOf α n) N x) := by
  obtain ⟨n₁, h1⟩ := exists_n0_pow_trunc W hw
  obtain ⟨n₂, h2⟩ := exists_n0_drift W hw
  obtain ⟨n₃, h3⟩ := no_excursion_asymp W hw
  have hK1 := K1_pos W
  have hK2 : 0 < K1 W ^ 2 := by positivity
  obtain ⟨n₄, h4⟩ := eventually_atTop.1
    (eventually_sq_mul_exp_le (δ := 2 * α - 1 - 2 * γ) (c := 1 / 512)
      (ε := 1 / (720 * K1 W ^ 2)) hw.delta_pos (by norm_num) (by positivity))
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun n hn N hN1 hNn hK => ?_⟩
  have hnn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnn4 : n₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hp1 := h1 n hnn1
  have hp2 := h2 n hnn2 N hNn
  have hp3 := h3 n hnn3 N hN1 hNn
  have hp4 := h4 n hnn4
  have hn1' : 1 ≤ n := hp1.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hB := hp3.1
  obtain ⟨x, hx1, hx2, hxmass⟩ := pigeonhole_mass W hB hK
  have hNR : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hNabs : |(N : ℝ)| = N := abs_of_nonneg (Nat.cast_nonneg N)
  have hNsq : Real.sqrt N ≤ Real.sqrt n := Real.sqrt_le_sqrt hNR
  have hd1 := (hp2 _ isCoord_fst (integral_Lstep W)).1
  have hd2 := (hp2 _ isCoord_snd (integral_Rstep W)).1
  refine ⟨x, ?_, ?_⟩
  · -- the norm bound
    have hb : K1 W * Real.sqrt N + driftC W * Real.sqrt n ≤ (K1 W + driftC W) * Real.sqrt n := by
      have := mul_le_mul_of_nonneg_left hNsq hK1.le
      nlinarith
    have c1 : |(x.1 : ℝ)| ≤ (K1 W + driftC W) * Real.sqrt n := by
      have : |(x.1 : ℝ)| ≤ |(x.1 : ℝ) - N * ∫ s, coord1 s ∂truncLaw W (yOf γ n)| +
          |(N : ℝ) * ∫ s, coord1 s ∂truncLaw W (yOf γ n)| := by
        calc _ = |((x.1 : ℝ) - N * ∫ s, coord1 s ∂truncLaw W (yOf γ n)) +
              N * ∫ s, coord1 s ∂truncLaw W (yOf γ n)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, hNabs] at this
      linarith
    have c2 : |(x.2 : ℝ)| ≤ (K1 W + driftC W) * Real.sqrt n := by
      have : |(x.2 : ℝ)| ≤ |(x.2 : ℝ) - N * ∫ s, coord2 s ∂truncLaw W (yOf γ n)| +
          |(N : ℝ) * ∫ s, coord2 s ∂truncLaw W (yOf γ n)| := by
        calc _ = |((x.2 : ℝ) - N * ∫ s, coord2 s ∂truncLaw W (yOf γ n)) +
              N * ∫ s, coord2 s ∂truncLaw W (yOf γ n)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, hNabs] at this
      linarith
    rw [Prod.norm_def, max_le_iff, Int.norm_eq_abs, Int.norm_eq_abs]
    exact ⟨c1, c2⟩
  · set y := yOf γ n with hy
    set q := qOf α n with hq
    have := isProbabilityMeasure_truncLaw W hB
    set Q : Measure (ℕ → Step) := Measure.infinitePi fun _ : ℕ => truncLaw W y with hQ
    have hqpos : (0 : ℝ) < (q : ℝ) / 2 := by
      have : 0 < q := Nat.floor_pos.2 (one_le_natCast_rpow hn1' hw.alpha_pos.le)
      have : (0 : ℝ) < q := by exact_mod_cast this
      positivity
    -- Q-mass of the free event
    have hsub : {ζ : ℕ → Step | ZwalkN ζ N = x} ⊆ freeEvent q N x ∪
        {ζ | ∃ j ∈ Finset.Icc 1 N, (q : ℝ) / 2 ≤ ‖ZwalkN ζ j‖} := by
      intro ζ hζ
      by_cases hbad : ∃ j ∈ Finset.Icc 1 N, (q : ℝ) / 2 ≤ ‖ZwalkN ζ j‖
      · exact Or.inr hbad
      · left
        refine ⟨hζ, fun j hj => ?_⟩
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simpa [ZwalkN] using hqpos
        · by_contra hcon
          exact hbad ⟨j, Finset.mem_Icc.2 ⟨h0, hj⟩, not_lt.1 hcon⟩
    have hQ1 : Q {ζ | ZwalkN ζ N = x} ≤ Q (freeEvent q N x) +
        Q {ζ | ∃ j ∈ Finset.Icc 1 N, (q : ℝ) / 2 ≤ ‖ZwalkN ζ j‖} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    set e : ℝ := 4 * n * Real.exp (-((n : ℝ) ^ (2 * α - 1 - 2 * γ) / 512)) with he
    have he0 : 0 ≤ e := by positivity
    have hQ2 : ENNReal.ofReal (1 / (18 * (K1 W ^ 2 * N))) - ENNReal.ofReal e ≤ Q (freeEvent q N x) := by
      rw [tsub_le_iff_right]
      calc ENNReal.ofReal (1 / (18 * (K1 W ^ 2 * N))) ≤ Q {ζ | ZwalkN ζ N = x} := hxmass
        _ ≤ _ := hQ1
        _ ≤ Q (freeEvent q N x) + ENNReal.ofReal e := by
            gcongr
            exact hp3.2
    -- change of measure
    have hν0 : W.nu (truncSet y) ≠ 0 := by
      intro h; rw [h] at hB; norm_num at hB
    have hcom := infinitePi_cond_le W.nu (measurableSet_truncSet y) hν0 N
      (measurableSet_freeEvent q N x) (depsBelow_freeEvent q N x) Step.east
    have hpow : ENNReal.ofReal (1 / 2) ≤ (W.nu (truncSet y)) ^ N := by
      have hfin : W.nu (truncSet y) ≠ ⊤ := measure_ne_top _ _
      calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal ((W.nu (truncSet y)).toReal ^ N) :=
            ENNReal.ofReal_le_ofReal (hp1.2 N hNn)
        _ = ENNReal.ofReal (W.nu (truncSet y)).toReal ^ N := ENNReal.ofReal_pow ENNReal.toReal_nonneg _
        _ = _ := by rw [ENNReal.ofReal_toReal hfin]
    have hP : ENNReal.ofReal (1 / 2) * Q (freeEvent q N x) ≤ W.lawN (freeEvent q N x) :=
      (mul_le_mul_left hpow _).trans hcom
    refine le_trans ?_ hP
    have hQ3 : ENNReal.ofReal (1 / (18 * (K1 W ^ 2 * N)) - e) ≤ Q (freeEvent q N x) := by
      rw [ENNReal.ofReal_sub _ he0]; exact hQ2
    have hreal : 1 / (40 * (K1 W ^ 2 * n)) ≤ 1 / 2 * (1 / (18 * (K1 W ^ 2 * N)) - e) := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
      have hKn : 0 < K1 W ^ 2 * n := by positivity
      have ha : 1 / (K1 W ^ 2 * n) / 18 ≤ 1 / (18 * (K1 W ^ 2 * N)) := by
        rw [div_div, mul_comm]
        refine one_div_le_one_div_of_le (by positivity) ?_
        gcongr
      have hexp : e ≤ 1 / (K1 W ^ 2 * n) / 180 := by
        have h5 : (n : ℝ) ^ 2 * Real.exp (-(1 / 512 * (n : ℝ) ^ (2 * α - 1 - 2 * γ))) ≤
            1 / (720 * K1 W ^ 2) := hp4
        have h6 : -(1 / 512 * (n : ℝ) ^ (2 * α - 1 - 2 * γ)) =
            -((n : ℝ) ^ (2 * α - 1 - 2 * γ) / 512) := by ring
        rw [h6] at h5
        rw [he, div_div, le_div_iff₀ (by positivity)]
        have h7 : 4 * (n : ℝ) * Real.exp (-((n : ℝ) ^ (2 * α - 1 - 2 * γ) / 512)) *
            (K1 W ^ 2 * n * 180) = 720 * K1 W ^ 2 *
              ((n : ℝ) ^ 2 * Real.exp (-((n : ℝ) ^ (2 * α - 1 - 2 * γ) / 512))) := by ring
        rw [h7]
        calc 720 * K1 W ^ 2 * ((n : ℝ) ^ 2 * Real.exp (-((n : ℝ) ^ (2 * α - 1 - 2 * γ) / 512)))
            ≤ 720 * K1 W ^ 2 * (1 / (720 * K1 W ^ 2)) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = 1 := by field_simp
      have ht : 1 / (40 * (K1 W ^ 2 * n)) = 1 / (K1 W ^ 2 * n) / 40 := by
        field_simp
      rw [ht]
      set t := 1 / (K1 W ^ 2 * n)
      linarith
    calc ENNReal.ofReal (1 / (40 * (K1 W ^ 2 * n)))
        ≤ ENNReal.ofReal (1 / 2 * (1 / (18 * (K1 W ^ 2 * N)) - e)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / (18 * (K1 W ^ 2 * N)) - e) :=
          ENNReal.ofReal_mul (by norm_num)
      _ ≤ ENNReal.ofReal (1 / 2) * Q (freeEvent q N x) := by gcongr

end BipolarBusemann.Internal.LocalLimit

end
