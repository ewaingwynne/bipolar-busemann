/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Infrastructure.Probability.BlockHoeffding
public import BipolarBusemann.Infrastructure.Probability.Scheffe

/-!
# LOC-2: window-pattern concentration under a sub-exponentially unlikely conditioning

Generic statement for an i.i.d. two-sided sequence `ξ : ℤ → S` with law
`μ = Measure.infinitePi (fun _ => ν)` (design `review/plans/local-limit-design.md` §2.4).  Let
`E k` be measurable events with `μ (E k) ≥ c₁ exp (-c₂ (n k)^α)`, `α < 1`, `n k → ∞`, and
`ρ k = μ[|E k]` the conditional law.  For a window length `w ≥ 1` and a pattern `a : Fin w → S`,
`window w j ξ = (ξ (j+1), …, ξ (j+w))`.

* `loc2_tail`: with `F = empFreq (n k - w) w a` the empirical frequency of `a` among the
  `n k - w` windows inside `[1, n k - 1]`,
  `ρ k {|F - ∏ ν{a i}| > δ + w/(n k - w)} → 0`
  (unconditioned Hoeffding of `BlockHoeffding`, divided by the lower bound on `μ (E k)`);
* `loc2_avg`: `windowAvg (ρ k) (n k - w) w a → ∏ ν{a i}`, the probability that the window at a
  uniform inside position equals `a`;
* `loc2_uniform`, `loc2_centered`: the same for a uniform start in `{0, …, n k - 1}` (windows
  not inside `[1, n k - 1]` count as failures), and for the centered window `ξ|[u-K+1, u+K]`,
  `w = 2K`;
* `loc2_tv`, `loc2_tv_uniform`: total-variation (`ℓ¹`) convergence on a countable alphabet, by
  the generic Scheffé lemma `Infrastructure.Scheffe.tendsto_tsum_abs_sub`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BipolarBusemann.Infrastructure.BlockHoeffding
open scoped ENNReal

namespace BipolarBusemann.Internal.LocalLimit.Window

variable {S : Type*} [MeasurableSpace S]

/-- The probability under `ρ` that the window at a uniformly chosen start `j ∈ {0, …, N-1}` equals
`a`. -/
def windowAvg (ρ : Measure (ℤ → S)) (N w : ℕ) (a : Fin w → S) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ range N, ρ.real (windowEvent w a j)

variable [MeasurableSingletonClass S]

theorem windowAvg_eq_integral (ρ : Measure (ℤ → S)) [IsProbabilityMeasure ρ] (N w : ℕ)
    (a : Fin w → S) : windowAvg ρ N w a = ∫ ω, empFreq N w a ω ∂ρ := by
  unfold windowAvg empFreq
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (integral_indicator_one (measurableSet_windowEvent w a j)).symm
  · intro j _
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_windowEvent w a j)

theorem abs_windowAvg_sub_le (ρ : Measure (ℤ → S)) [IsProbabilityMeasure ρ] (N w : ℕ) (hN : 0 < N)
    (a : Fin w → S) (p ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) :
    |windowAvg ρ N w a - p| ≤ ε + ρ.real {ω | ε < |empFreq N w a ω - p|} := by
  have hmeas : Measurable fun ω => |empFreq N w a ω - p| :=
    ((measurable_empFreq N w a).sub measurable_const).abs
  have hbd : ∀ ω, |empFreq N w a ω - p| ≤ 1 := fun ω => by
    have h0 := empFreq_nonneg N w a ω
    have h1 := empFreq_le_one N w a ω hN
    rw [abs_le]; constructor <;> linarith
  have hGmeas : MeasurableSet {ω | ε < |empFreq N w a ω - p|} :=
    measurableSet_lt measurable_const hmeas
  have hint : Integrable (fun ω => |empFreq N w a ω - p|) ρ :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hbd ω)
  have hFint : Integrable (empFreq N w a) ρ :=
    Integrable.of_bound (measurable_empFreq N w a).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (empFreq_nonneg N w a ω)]
        exact empFreq_le_one N w a ω hN)
  have h1 : windowAvg ρ N w a - p = ∫ ω, (empFreq N w a ω - p) ∂ρ := by
    rw [windowAvg_eq_integral, integral_sub hFint (integrable_const p)]
    simp
  have hrhs : Integrable (fun ω => ε + ({ω | ε < |empFreq N w a ω - p|}).indicator
      (fun _ => (1 : ℝ)) ω) ρ :=
    (integrable_const ε).add ((integrable_const (1 : ℝ)).indicator hGmeas)
  have h2 : ∫ ω, |empFreq N w a ω - p| ∂ρ ≤
      ∫ ω, (ε + ({ω | ε < |empFreq N w a ω - p|}).indicator (fun _ => (1 : ℝ)) ω) ∂ρ := by
    refine integral_mono hint hrhs fun ω => ?_
    by_cases hω : ε < |empFreq N w a ω - p|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ε < |empFreq N w a ω - p|} from hω)]
      linarith [hbd ω]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε < |empFreq N w a ω - p|} from hω)]
      linarith [not_lt.1 hω]
  have h3 : ∫ ω, (ε + ({ω | ε < |empFreq N w a ω - p|}).indicator (fun _ => (1 : ℝ)) ω) ∂ρ
      = ε + ρ.real {ω | ε < |empFreq N w a ω - p|} := by
    rw [integral_add (integrable_const ε) ((integrable_const (1 : ℝ)).indicator hGmeas),
      integral_const, integral_indicator_const _ hGmeas]
    simp
  rw [h1]
  calc |∫ ω, (empFreq N w a ω - p) ∂ρ| ≤ ∫ ω, |empFreq N w a ω - p| ∂ρ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ρ)
          (fun ω => empFreq N w a ω - p)
    _ ≤ _ := h2.trans h3.le


theorem tendsto_exp_rpow_sub {c a b α : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hα : α < 1) :
    Tendsto (fun x : ℝ => Real.exp (c * x ^ α - a * x + b)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => x ^ (-(1 - α))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hev : ∀ᶠ x : ℝ in atTop, x ^ (-(1 - α)) ≤ a / (2 * (c + 1)) :=
    h0.eventually (ge_mem_nhds (by positivity))
  have hlin : Tendsto (fun x : ℝ => -(a / 2) * x + b) atTop atBot := by
    have := (tendsto_id.const_mul_atTop_of_neg (show -(a / 2) < 0 by linarith))
    exact tendsto_atBot_add_const_right _ _ this
  have hbot : Tendsto (fun x : ℝ => c * x ^ α - a * x + b) atTop atBot := by
    refine tendsto_atBot_mono' _ ?_ hlin
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have e : x ^ α = x * x ^ (-(1 - α)) := by
      have := Real.rpow_add hx0 1 (-(1 - α))
      rw [Real.rpow_one] at this
      rw [← this]; congr 1; ring
    have h1 : c * x ^ α ≤ (a / 2) * x := by
      rw [e]
      have : x ^ (-(1 - α)) * c ≤ a / 2 := by
        calc x ^ (-(1 - α)) * c ≤ a / (2 * (c + 1)) * c :=
              mul_le_mul_of_nonneg_right hx hc
          _ ≤ a / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      nlinarith
    nlinarith
  exact Real.tendsto_exp_atBot.comp hbot

theorem cond_real_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) {m : ℝ} (hm : 0 < m) (hμE : ENNReal.ofReal m ≤ μ E)
    (G : Set Ω) : (μ[|E]).real G ≤ μ.real G / m := by
  have h1 : m ≤ (μ E).toReal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hμE
  rw [Measure.real, cond_apply hE μ G, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have h2 : (μ (E ∩ G)).toReal ≤ μ.real G :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
  rw [div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hm h1) h2 ENNReal.toReal_nonneg (inv_nonneg.2 hm.le)

variable {ν : Measure S} [IsProbabilityMeasure ν]

/-- **LOC-2, tail form.**  Under the i.i.d. law conditioned on events `E k` of probability at least
`c₁ exp (-c₂ (n k)^α)` with `α < 1`, the empirical frequency of a window pattern among the
`n k - w` windows inside `[1, n k - 1]` is within `δ + w/(n k - w)` of `∏ ν {a i}`, except on a
conditional event whose probability tends to `0`. -/
theorem loc2_tail (w : ℕ) (hw : 0 < w) (a : Fin w → S) (E : ℕ → Set (ℤ → S))
    (hE : ∀ k, MeasurableSet (E k)) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hα : α < 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      (Measure.infinitePi fun _ : ℤ => ν) (E k)) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k => (((Measure.infinitePi fun _ : ℤ => ν)[|E k]).real
      {ω | δ + (w : ℝ) / ((n k - w : ℕ) : ℝ) < |empFreq (n k - w) w a ω - ∏ i, ν.real {a i}|}))
      atTop (𝓝 0) := by
  set μ : Measure (ℤ → S) := Measure.infinitePi fun _ : ℤ => ν with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hnr : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hφ : Tendsto (fun k => 4 * w / c₁ * Real.exp (c₂ * (n k : ℝ) ^ α - (2 * δ ^ 2 / w) * n k
      + 4 * δ ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_exp_rpow_sub (c := c₂) (a := 2 * δ ^ 2 / w) (b := 4 * δ ^ 2) (α := α)
      hc₂ (by positivity) hα).comp hnr
    simpa using this.const_mul (4 * w / c₁)
  refine squeeze_zero' (Eventually.of_forall fun k => measureReal_nonneg) ?_ hφ
  filter_upwards [hn.eventually_ge_atTop (2 * w)] with k hk
  have hm : 0 < c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α)) := by positivity
  refine (cond_real_le (hE k) hm (hlow k) _).trans ?_
  have hL : 0 < (n k - w) / w := Nat.div_pos (by omega) hw
  have hH := empFreq_hoeffding (ν := ν) w (n k - w) hw hL δ hδ a
  have hdiv : (n k : ℝ) / w - 2 ≤ (((n k - w) / w : ℕ) : ℝ) := by
    have h1 : n k - w < ((n k - w) / w) * w + w := Nat.lt_div_mul_add hw
    have h2 : (n k : ℝ) - w < ((((n k - w) / w : ℕ) : ℝ)) * w + w := by
      have : ((n k - w : ℕ) : ℝ) < ((((n k - w) / w : ℕ) : ℝ)) * w + w := by exact_mod_cast h1
      rwa [Nat.cast_sub (by omega)] at this
    rw [div_sub' (by positivity), div_le_iff₀ hwr]
    nlinarith
  calc μ.real _ / (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α)))
      ≤ (4 * w * Real.exp (-2 * δ ^ 2 * (((n k - w) / w : ℕ) : ℝ))) /
          (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) :=
        div_le_div_of_nonneg_right hH hm.le
    _ ≤ (4 * w * Real.exp (-2 * δ ^ 2 * ((n k : ℝ) / w - 2))) /
          (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) := by
        refine div_le_div_of_nonneg_right ?_ hm.le
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_nonneg δ]
    _ = 4 * w / c₁ * Real.exp (c₂ * (n k : ℝ) ^ α - (2 * δ ^ 2 / w) * n k + 4 * δ ^ 2) := by
        have e1 : Real.exp (c₂ * (n k : ℝ) ^ α - (2 * δ ^ 2 / w) * n k + 4 * δ ^ 2) =
            Real.exp (-2 * δ ^ 2 * ((n k : ℝ) / w - 2)) / Real.exp (-(c₂ * (n k : ℝ) ^ α)) := by
          rw [← Real.exp_sub]; congr 1; field_simp; ring
        rw [e1]
        field_simp

/-- The probability that a window at a uniform start `j ∈ {0, …, n-1}` lies inside `[1, n-1]`
(that is, `j + w < n`) and equals `a`. -/
def uniformWindowProb (ρ : Measure (ℤ → S)) (n w : ℕ) (a : Fin w → S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ range n, if j + w < n then ρ.real (windowEvent w a j) else 0

omit [MeasurableSingletonClass S] in
theorem uniformWindowProb_eq (ρ : Measure (ℤ → S)) (n w : ℕ) (a : Fin w → S) :
    uniformWindowProb ρ n w a = ((n - w : ℕ) : ℝ) / n * windowAvg ρ (n - w) w a := by
  unfold uniformWindowProb windowAvg
  rw [← Finset.sum_filter]
  have : (range n).filter (fun j => j + w < n) = range (n - w) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]
  rcases Nat.eq_zero_or_pos (n - w) with h | h
  · simp [h]
  · have : ((n - w : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp

/-- **LOC-2.**  The average over the `n k - w` window positions of the conditional probability that
the window equals `a` converges to `∏ ν {a i}`. -/
theorem loc2_avg (w : ℕ) (hw : 0 < w) (a : Fin w → S) (E : ℕ → Set (ℤ → S))
    (hE : ∀ k, MeasurableSet (E k)) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hα : α < 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      (Measure.infinitePi fun _ : ℤ => ν) (E k)) :
    Tendsto (fun k => windowAvg ((Measure.infinitePi fun _ : ℤ => ν)[|E k]) (n k - w) w a)
      atTop (𝓝 (∏ i, ν.real {a i})) := by
  set μ : Measure (ℤ → S) := Measure.infinitePi fun _ : ℤ => ν with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hN : Tendsto (fun k => ((n k - w : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat w).comp hn)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := loc2_tail w hw a E hE n hn hc₁ hc₂ hα hlow (ε / 3) (by positivity)
  have h2 : Tendsto (fun k => (w : ℝ) / ((n k - w : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  filter_upwards [(Metric.tendsto_nhds.1 h1) (ε / 3) (by positivity),
    (Metric.tendsto_nhds.1 h2) (ε / 3) (by positivity), hN.eventually_gt_atTop 0] with k hk1 hk2 hk3
  have hpos : 0 < c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α)) := by positivity
  have hE0 : μ (E k) ≠ 0 := by
    intro h0
    have := hlow k
    rw [h0] at this
    exact absurd (ENNReal.ofReal_pos.2 hpos) (not_lt.2 (le_zero_iff.1 this ▸ le_rfl))
  have : IsProbabilityMeasure (μ[|E k]) := cond_isProbabilityMeasure hE0
  have hNpos : 0 < n k - w := by exact_mod_cast hk3
  have hp := prodReal_mem_Icc (ν := ν) w a
  have hb := abs_windowAvg_sub_le (μ[|E k]) (n k - w) w hNpos a (∏ i, ν.real {a i})
    (ε / 3 + (w : ℝ) / ((n k - w : ℕ) : ℝ)) hp.1 hp.2 (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk1
  rw [Real.dist_eq, sub_zero] at hk2
  rw [Real.dist_eq]
  have h4 := lt_of_le_of_lt (le_abs_self ((w : ℝ) / ((n k - w : ℕ) : ℝ))) hk2
  linarith

/-- **LOC-2, uniform position.**  The probability that a window at a uniform start in
`{0, …, n k - 1}` lies inside `[1, n k - 1]` and equals `a` converges to `∏ ν {a i}`. -/
theorem loc2_uniform (w : ℕ) (hw : 0 < w) (a : Fin w → S) (E : ℕ → Set (ℤ → S))
    (hE : ∀ k, MeasurableSet (E k)) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hα : α < 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      (Measure.infinitePi fun _ : ℤ => ν) (E k)) :
    Tendsto (fun k => uniformWindowProb ((Measure.infinitePi fun _ : ℤ => ν)[|E k]) (n k) w a)
      atTop (𝓝 (∏ i, ν.real {a i})) := by
  have h1 := loc2_avg w hw a E hE n hn hc₁ hc₂ hα hlow
  have hnr : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h2 : Tendsto (fun k => ((n k - w : ℕ) : ℝ) / (n k : ℝ)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun k => 1 - (w : ℝ) / (n k : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hnr)
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hn.eventually_ge_atTop w, hnr.eventually_gt_atTop 0] with k hk hk0
    rw [Nat.cast_sub hk]
    field_simp
  have := h2.mul h1
  rw [one_mul] at this
  exact this.congr fun k => (uniformWindowProb_eq _ _ _ _).symm

/-- The probability that the window `ξ|[u-K+1, u+K]` at a uniform position `u ∈ {0, …, n-1}` lies
inside `[1, n-1]` and equals `a` (here `w = 2K`). -/
def centeredWindowProb (ρ : Measure (ℤ → S)) (n K : ℕ) (a : Fin (2 * K) → S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ u ∈ range n,
    if K ≤ u ∧ u + K < n then ρ.real (windowEvent (2 * K) a ((u : ℤ) - K)) else 0

omit [MeasurableSingletonClass S] in
theorem centeredWindowProb_eq (ρ : Measure (ℤ → S)) (n K : ℕ) (a : Fin (2 * K) → S) :
    centeredWindowProb ρ n K a = uniformWindowProb ρ n (2 * K) a := by
  unfold centeredWindowProb uniformWindowProb
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun u => u - K) (fun j => j + K) ?_ ?_ ?_ ?_ ?_
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu; omega
  · intro j hj; simp
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    have : ((u - K : ℕ) : ℤ) = (u : ℤ) - K := by omega
    rw [this]

/-- **LOC-2, centered form** (the form used by the assembly): the window `ξ|[U-K+1, U+K]` at a
uniform position `U` equals `a` with probability converging to `∏ ν {a i}`. -/
theorem loc2_centered (K : ℕ) (hK : 0 < K) (a : Fin (2 * K) → S) (E : ℕ → Set (ℤ → S))
    (hE : ∀ k, MeasurableSet (E k)) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hα : α < 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      (Measure.infinitePi fun _ : ℤ => ν) (E k)) :
    Tendsto (fun k => centeredWindowProb ((Measure.infinitePi fun _ : ℤ => ν)[|E k]) (n k) K a)
      atTop (𝓝 (∏ i, ν.real {a i})) := by
  simp_rw [centeredWindowProb_eq]
  exact loc2_uniform (2 * K) (by omega) a E hE n hn hc₁ hc₂ hα hlow

/-! ### Total variation -/

section TV

variable [Countable S]

theorem hasSum_measureReal_singleton {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [Countable β] (m : Measure β) [IsProbabilityMeasure m] :
    HasSum (fun b => m.real {b}) 1 := by
  have h : (∑' b, m {b}) = 1 := by
    rw [← measure_univ (μ := m)]
    have : (Set.univ : Set β) = ⋃ b, {b} := by ext; simp
    conv_rhs => rw [this]
    exact (measure_iUnion (fun i j hij => by simpa using hij) (fun b => measurableSet_singleton b)).symm
  have hne : (∑' b, m {b}) ≠ ⊤ := by rw [h]; exact ENNReal.one_ne_top
  have := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (fun b => measure_ne_top _ _), h, ENNReal.toReal_one] at this
  simpa [Measure.real] using this

/-- The pattern probabilities `∏ ν {a i}` form a probability mass function. -/
theorem hasSum_prodReal (w : ℕ) :
    HasSum (fun a : Fin w → S => ∏ i, ν.real {a i}) 1 := by
  have h := hasSum_measureReal_singleton (β := Fin w → S)
    ((Measure.infinitePi fun _ : ℤ => ν).map (window w 0))
  have hm : ∀ a : Fin w → S, ((Measure.infinitePi fun _ : ℤ => ν).map (window w 0)).real {a} =
      ∏ i, ν.real {a i} := by
    intro a
    rw [Measure.real, Measure.map_apply (measurable_window w 0) (measurableSet_singleton a)]
    have e : window w 0 ⁻¹' {a} = windowEvent w a 0 := rfl
    rw [e, infinitePi_windowEvent, ENNReal.toReal_prod]
    rfl
  simpa [hm] using h

/-- `windowAvg` is a probability mass function in the pattern. -/
theorem hasSum_windowAvg (ρ : Measure (ℤ → S)) [IsProbabilityMeasure ρ] (N w : ℕ) (hN : 0 < N) :
    HasSum (fun a : Fin w → S => windowAvg ρ N w a) 1 := by
  have hj : ∀ j ∈ range N, HasSum (fun a : Fin w → S => ρ.real (windowEvent w a j)) 1 := by
    intro j _
    have : IsProbabilityMeasure (ρ.map (window w j)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_window w j).aemeasurable).2 inferInstance
    have h := hasSum_measureReal_singleton (β := Fin w → S) (ρ.map (window w j))
    have hm : ∀ a : Fin w → S, (ρ.map (window w j)).real {a} = ρ.real (windowEvent w a j) := by
      intro a
      rw [Measure.real, Measure.map_apply (measurable_window w j) (measurableSet_singleton a)]
      rfl
    simpa [hm] using h
  have := (hasSum_sum hj).mul_left ((N : ℝ)⁻¹)
  have hNr : (N : ℝ)⁻¹ * ∑ j ∈ range N, (1 : ℝ) = 1 := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [this]
  rw [hNr] at this
  exact this

omit [MeasurableSingletonClass S] [Countable S] in
theorem windowAvg_nonneg (ρ : Measure (ℤ → S)) (N w : ℕ) (a : Fin w → S) :
    0 ≤ windowAvg ρ N w a :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => measureReal_nonneg)

/-- **LOC-2, total-variation form.**  The conditional law of the window at a uniform position
inside `[1, n k - 1]` converges in total variation (`ℓ¹`) to the product law `ν^{⊗w}`. -/
theorem loc2_tv (w : ℕ) (hw : 0 < w) (E : ℕ → Set (ℤ → S))
    (hE : ∀ k, MeasurableSet (E k)) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hα : α < 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      (Measure.infinitePi fun _ : ℤ => ν) (E k)) :
    Tendsto (fun k => ∑' a : Fin w → S,
      |windowAvg ((Measure.infinitePi fun _ : ℤ => ν)[|E k]) (n k - w) w a - ∏ i, ν.real {a i}|)
      atTop (𝓝 0) := by
  set μ : Measure (ℤ → S) := Measure.infinitePi fun _ : ℤ => ν with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  refine Infrastructure.Scheffe.tendsto_tsum_abs_sub (l := atTop)
    (fun k a => windowAvg (μ[|E k]) (n k - w) w a) (fun a => ∏ i, ν.real {a i})
    (Eventually.of_forall fun k a => windowAvg_nonneg _ _ _ a)
    (fun a => (prodReal_mem_Icc (ν := ν) w a).1) ?_ (hasSum_prodReal w) ?_
  · filter_upwards [((tendsto_sub_atTop_nat w).comp hn).eventually_gt_atTop 0] with k hk
    have hpos : 0 < c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α)) := by positivity
    have hE0 : μ (E k) ≠ 0 := by
      intro h0
      have := hlow k
      rw [h0] at this
      exact absurd (ENNReal.ofReal_pos.2 hpos) (not_lt.2 (le_zero_iff.1 this ▸ le_rfl))
    have : IsProbabilityMeasure (μ[|E k]) := cond_isProbabilityMeasure hE0
    exact hasSum_windowAvg _ _ _ hk
  · intro a
    exact loc2_avg w hw a E hE n hn hc₁ hc₂ hα hlow

/-- **LOC-2, total-variation form with the uniform start over all of `{0, …, n k - 1}`**: the
sub-probability mass function `a ↦ P[U + w < n ∧ window at U = a | E]` also converges to
`ν^{⊗w}` in `ℓ¹`. -/
theorem loc2_tv_uniform (w : ℕ) (hw : 0 < w) (E : ℕ → Set (ℤ → S))
    (hE : ∀ k, MeasurableSet (E k)) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hα : α < 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      (Measure.infinitePi fun _ : ℤ => ν) (E k)) :
    Tendsto (fun k => ∑' a : Fin w → S,
      |uniformWindowProb ((Measure.infinitePi fun _ : ℤ => ν)[|E k]) (n k) w a
        - ∏ i, ν.real {a i}|) atTop (𝓝 0) := by
  set μ : Measure (ℤ → S) := Measure.infinitePi fun _ : ℤ => ν with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hT := loc2_tv w hw E hE n hn hc₁ hc₂ hα hlow
  have hnr : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hc : Tendsto (fun k => 1 - (w : ℝ) / (n k : ℝ)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun k => 1 - (w : ℝ) / (n k : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hnr)
    rwa [sub_zero] at h3
  have hbound : Tendsto (fun k => (1 - (w : ℝ) / (n k : ℝ)) * ∑' a : Fin w → S,
      |windowAvg (μ[|E k]) (n k - w) w a - ∏ i, ν.real {a i}| + (w : ℝ) / (n k : ℝ))
      atTop (𝓝 0) := by
    have h1 := hc.mul hT
    have h2 : Tendsto (fun k => (w : ℝ) / (n k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnr
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun k => tsum_nonneg fun a => abs_nonneg _) ?_ hbound
  filter_upwards [hn.eventually_ge_atTop w, hnr.eventually_gt_atTop 0,
    ((tendsto_sub_atTop_nat w).comp hn).eventually_gt_atTop 0] with k hk hk0 hk1
  have hpos : 0 < c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α)) := by positivity
  have hE0 : μ (E k) ≠ 0 := by
    intro h0
    have := hlow k
    rw [h0] at this
    exact absurd (ENNReal.ofReal_pos.2 hpos) (not_lt.2 (le_zero_iff.1 this ▸ le_rfl))
  have : IsProbabilityMeasure (μ[|E k]) := cond_isProbabilityMeasure hE0
  have hx := hasSum_windowAvg (μ[|E k]) (n k - w) w hk1
  have hp := hasSum_prodReal (ν := ν) w
  set x : (Fin w → S) → ℝ := fun a => windowAvg (μ[|E k]) (n k - w) w a with hxdef
  set p : (Fin w → S) → ℝ := fun a => ∏ i, ν.real {a i} with hpdef
  set c : ℝ := 1 - (w : ℝ) / (n k : ℝ) with hcdef
  have hc0 : 0 ≤ c := by
    rw [hcdef, sub_nonneg, div_le_one hk0]; exact_mod_cast hk
  have hc1 : c ≤ 1 := by
    rw [hcdef]; have : 0 ≤ (w : ℝ) / (n k : ℝ) := by positivity
    linarith
  have hxsub : Summable fun a => |x a - p a| :=
    (hx.summable.sub hp.summable).abs
  have hrhs : Summable fun a => c * |x a - p a| + (1 - c) * p a :=
    (hxsub.mul_left c).add (hp.summable.mul_left (1 - c))
  have hpt : ∀ a, |uniformWindowProb (μ[|E k]) (n k) w a - p a| ≤
      c * |x a - p a| + (1 - c) * p a := by
    intro a
    rw [uniformWindowProb_eq]
    have hcn : ((n k - w : ℕ) : ℝ) / (n k : ℝ) = c := by
      rw [hcdef, Nat.cast_sub hk]; field_simp
    rw [hcn]
    have hp0 : 0 ≤ p a := (prodReal_mem_Icc (ν := ν) w a).1
    have e : c * x a - p a = c * (x a - p a) - (1 - c) * p a := by ring
    rw [e]
    calc |c * (x a - p a) - (1 - c) * p a| ≤ |c * (x a - p a)| + |(1 - c) * p a| := abs_sub _ _
      _ = c * |x a - p a| + (1 - c) * p a := by
          rw [abs_mul, abs_of_nonneg hc0, abs_mul, abs_of_nonneg (show 0 ≤ 1 - c by linarith), abs_of_nonneg hp0]
  have hsum : Summable fun a => |uniformWindowProb (μ[|E k]) (n k) w a - p a| :=
    Summable.of_nonneg_of_le (fun a => abs_nonneg _) hpt hrhs
  calc ∑' a, |uniformWindowProb (μ[|E k]) (n k) w a - p a|
      ≤ ∑' a, (c * |x a - p a| + (1 - c) * p a) := hsum.tsum_le_tsum hpt hrhs
    _ = c * ∑' a, |x a - p a| + (1 - c) := by
        rw [(hxsub.mul_left c).tsum_add (hp.summable.mul_left (1 - c)), tsum_mul_left,
          tsum_mul_left, hp.tsum_eq, mul_one]
    _ = _ := by rw [hcdef]; ring

end TV

end BipolarBusemann.Internal.LocalLimit.Window
