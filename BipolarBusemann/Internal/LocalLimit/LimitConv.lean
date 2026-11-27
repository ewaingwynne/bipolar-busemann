/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.LimitWin
public import BipolarBusemann.Internal.LocalLimit.WindowStep
public import BipolarBusemann.Internal.LocalLimit.ExhaustMain
public import BipolarBusemann.Internal.LocalLimit.LimitCompat

/-!
# Convergence of the cylinder probabilities (packet LL-B5, deliverable 3, part 3)

For fixed `r'` and a ball class `c0`, along an admissible sequence `n k`,
`lawMnRooted (n k) ℓ r {x | x.ball r' = c0} → μ {x | x.ball r' = c0}`, where `μ` is any measure
satisfying `W.IsPlaneLaw`.  The proof combines the finite law as a uniform-edge walk law
(`lawMnRooted_eq_cond`), Lemma DC (iii) (`abs_avg_sub_pSet_le`), LOC-2 in total variation
(`abs_pSet_sub_le`), and Lemma DC (ii) with `P(G_{K,r'}) → 1`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Finset Filter
open BipolarBusemann.Infrastructure.BlockHoeffding (window)
open BipolarBusemann.Internal.LocalLimit.Window (uniformWindowProb)

namespace BipolarBusemann

namespace Internal.LocalLimit.Limit

open Ball KState

theorem measurableSet_cyl_ball (r' : ℕ) (c0 : BallClass) :
    MeasurableSet {x : LocalMap | x.ball r' = c0} :=
  (DirectedDistances.Probability.isOpen_localCylinder
    (fun r (x : LocalMap) => LocalMap.ball r x) r' c0).measurableSet

/-- The finite rooted law of a cylinder, as an average of conditional ball probabilities. -/
theorem real_lawMnRooted_cyl (W : Weights) {m ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hP : W.lawZ (coneEvent (m + 1) ℓ r) ≠ 0) (r' : ℕ) (c0 : BallClass) :
    (W.lawMnRooted (m + 1) ℓ r).real {x : LocalMap | x.ball r' = c0} =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (m + 1),
        (W.lawZ[|coneEvent (m + 1) ℓ r]).real (evB r' c0 m j) := by
  haveI : IsProbabilityMeasure (W.lawZ[|coneEvent (m + 1) ℓ r]) := cond_isProbabilityMeasure hP
  rw [Measure.real, lawMnRooted_eq_cond W hℓ hr (measurableSet_cyl_ball r' c0)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => (W.lawZ[|coneEvent (m + 1) ℓ r]).real (evB r' c0 m j))
    (m + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evT_cyl_eq r' c0 m j (by omega)]
  rfl

theorem real_mono_ae {μ : Measure (ℤ → Step)} [IsFiniteMeasure μ] {s t : Set (ℤ → Step)}
    (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- The window event at `-K` of the pattern set `PGc`, compared with the plane cylinder (Lemma DC (ii)). -/
theorem abs_plane_sub_window_le (W : Weights) (r' : ℕ) (c0 : BallClass) (K : ℕ) :
    |W.lawZ.real {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ PGc K r' c0} -
        W.lawZ.real {ξ | ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball r' = c0}| ≤
      W.lawZ.real {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ (PG K r')ᶜ} := by
  haveI := Exhaust.instIsProbabilityMeasureLawZ W
  have h1 : {ξ | ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball r' = c0} ≤ᵐ[W.lawZ]
      {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ PGc K r' c0} ∪
        {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ (PG K r')ᶜ} := by
    filter_upwards [Exhaust.ae_ballOfPlane_ne_none W] with ξ hne hPl
    obtain ⟨y, hy, hyc⟩ := hPl
    by_cases hG : GPat K r' (window (2 * K) (-(K : ℤ)) ξ)
    · left
      have := ballOfPlane_ball_eq ξ (K := K) (r := r') hG hy
      exact ⟨hG, this.symm.trans hyc⟩
    · right; exact hG
  have h2 : {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ PGc K r' c0} ≤ᵐ[W.lawZ]
      {ξ | ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball r' = c0} ∪
        {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ (PG K r')ᶜ} := by
    filter_upwards [Exhaust.ae_ballOfPlane_ne_none W] with ξ hne hW
    obtain ⟨hG, hB⟩ := hW
    left
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    refine ⟨x, hx, ?_⟩
    have := ballOfPlane_ball_eq ξ (K := K) (r := r') hG hx
    rw [this]; exact hB
  have h1' := (real_mono_ae h1).trans (measureReal_union_le _ _)
  have h2' := (real_mono_ae h2).trans (measureReal_union_le _ _)
  rw [abs_le]
  constructor <;> linarith

/-- **The key estimate** for a fixed pair `(n, K)` with `n = m + 1 ≥ 2K`. -/
theorem abs_cyl_sub_le (W : Weights) {m ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hP : W.lawZ (coneEvent (m + 1) ℓ r) ≠ 0) {μ : Measure LocalMap} (hμ : W.IsPlaneLaw μ)
    (r' : ℕ) (c0 : BallClass) {K : ℕ} (hK : 2 * K ≤ m + 1) :
    |(W.lawMnRooted (m + 1) ℓ r).real {x : LocalMap | x.ball r' = c0} -
        μ.real {x : LocalMap | x.ball r' = c0}| ≤
      2 * K / ((m + 1 : ℕ) : ℝ) +
        2 * ∑' a : Fin (2 * K) → Step,
          |uniformWindowProb (W.lawZ[|coneEvent (m + 1) ℓ r]) (m + 1) (2 * K) a -
            ∏ i, W.nu.real {a i}| +
        2 * W.lawZ.real {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ (PG K r')ᶜ} := by
  haveI := Exhaust.instIsProbabilityMeasureLawZ W
  haveI : IsProbabilityMeasure (W.lawZ[|coneEvent (m + 1) ℓ r]) := cond_isProbabilityMeasure hP
  set ρ := W.lawZ[|coneEvent (m + 1) ℓ r] with hρ
  set TV := ∑' a : Fin (2 * K) → Step, |uniformWindowProb ρ (m + 1) (2 * K) a -
    ∏ i, W.nu.real {a i}| with hTV
  set qK := W.lawZ.real {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ (PG K r')ᶜ} with hqK
  have hF := real_lawMnRooted_cyl W hℓ hr hP r' c0
  have h1 := abs_avg_sub_pSet_le ρ r' c0 (m := m) (K := K) hK
  rw [← hF] at h1
  have h2 := abs_pSet_sub_le W.nu ρ (m + 1) (2 * K) (PGc K r' c0)
  have h2' := abs_pSet_sub_le W.nu ρ (m + 1) (2 * K) (PG K r')ᶜ
  have e1 : (Measure.infinitePi fun _ : ℤ => W.nu).real
      {ξ | window (2 * K) 0 ξ ∈ PGc K r' c0} =
      W.lawZ.real {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ PGc K r' c0} := by
    rw [real_window_eq W.nu (2 * K) 0, ← real_window_eq W.nu (2 * K) (-(K : ℤ))]
    rfl
  have e2 : (Measure.infinitePi fun _ : ℤ => W.nu).real
      {ξ | window (2 * K) 0 ξ ∈ (PG K r')ᶜ} = qK := by
    rw [real_window_eq W.nu (2 * K) 0, hqK, ← real_window_eq W.nu (2 * K) (-(K : ℤ))]
    rfl
  rw [e1] at h2
  rw [e2] at h2'
  have h3 := abs_plane_sub_window_le W r' c0 K
  have e3 : μ.real {x : LocalMap | x.ball r' = c0} =
      W.lawZ.real {ξ | ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball r' = c0} := by
    rw [Measure.real, Measure.real, hμ r' c0]
  rw [e3]
  have h3' : |W.lawZ.real {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ PGc K r' c0} -
        W.lawZ.real {ξ | ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball r' = c0}| ≤ qK := h3
  rw [abs_le] at h1 h2 h2' h3' ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h2'.1, h2'.2, h3'.1, h3'.2]

theorem abs_cyl_sub_le' (W : Weights) {n ℓ r : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hP : W.lawZ (coneEvent n ℓ r) ≠ 0) {μ : Measure LocalMap} (hμ : W.IsPlaneLaw μ)
    (r' : ℕ) (c0 : BallClass) {K : ℕ} (hK : 2 * K ≤ n) :
    |(W.lawMnRooted n ℓ r).real {x : LocalMap | x.ball r' = c0} -
        μ.real {x : LocalMap | x.ball r' = c0}| ≤
      2 * K / (n : ℝ) +
        2 * ∑' a : Fin (2 * K) → Step,
          |uniformWindowProb (W.lawZ[|coneEvent n ℓ r]) n (2 * K) a -
            ∏ i, W.nu.real {a i}| +
        2 * W.lawZ.real {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ (PG K r')ᶜ} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact abs_cyl_sub_le W hℓ hr hP hμ r' c0 hK

theorem tendsto_qK (W : Weights) (r' : ℕ) :
    Tendsto (fun K : ℕ => W.lawZ.real {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ (PG K r')ᶜ}) atTop (𝓝 0) := by
  haveI := Exhaust.instIsProbabilityMeasureLawZ W
  have h := Exhaust.tendsto_lawZ_GEv W r'
  have h2 : Tendsto (fun K : ℕ => (W.lawZ (GEv K r')).toReal) atTop (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
    simpa [Function.comp_def] using this
  have h3 : Tendsto (fun K : ℕ => 1 - (W.lawZ (GEv K r')).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  refine h3.congr fun K => ?_
  have hc : {ξ | window (2 * K) (-(K : ℤ)) ξ ∈ (PG K r')ᶜ} = (GEv K r')ᶜ := rfl
  rw [hc, measureReal_compl (measurableSet_GEv K r')]
  simp [Measure.real]

/-- **Convergence of the cylinder probabilities.** -/
theorem tendsto_real_cyl (W : Weights) {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (n : ℕ → ℕ)
    (hn : StrictMono n) (hn1 : ∀ k, 1 ≤ n k) {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      W.lawZ (coneEvent (n k) ℓ r))
    {μ : Measure LocalMap} (hμ : W.IsPlaneLaw μ) (r' : ℕ) (c0 : BallClass) :
    Tendsto (fun k => (W.lawMnRooted (n k) ℓ r).real {x : LocalMap | x.ball r' = c0}) atTop
      (𝓝 (μ.real {x : LocalMap | x.ball r' = c0})) := by
  have hP : ∀ k, W.lawZ (coneEvent (n k) ℓ r) ≠ 0 := fun k h0 => by
    have h1 := hlow k
    rw [h0] at h1
    have hpos : 0 < c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α)) := by positivity
    exact (ENNReal.ofReal_pos.2 hpos).ne' (le_zero_iff.1 h1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε6 : (0 : ℝ) < ε / 6 := by positivity
  obtain ⟨K, hqK, hK1⟩ := (((tendsto_qK W r').eventually (gt_mem_nhds hε6)).and
    (eventually_ge_atTop 1)).exists
  have hTV := WindowStep.loc2_cone_tv_uniform (2 * K) (by omega) W ℓ r n hn hc₁ hc₂ hα hlow
  have hdiv : Tendsto (fun k => 2 * (K : ℝ) / (n k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop)
  filter_upwards [hTV.eventually (gt_mem_nhds hε6), hdiv.eventually (gt_mem_nhds hε6),
    hn.tendsto_atTop.eventually_ge_atTop (2 * K)] with k h1 h2 h3
  have key := abs_cyl_sub_le' W (hn1 k) hℓ hr (hP k) hμ r' c0 (K := K) h3
  rw [Real.dist_eq]
  linarith

end Internal.LocalLimit.Limit

end BipolarBusemann

end
