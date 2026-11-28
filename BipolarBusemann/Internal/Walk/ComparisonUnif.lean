module

public import BipolarBusemann.Internal.Walk.ComparisonFdd

/-!
# Step V3: local uniformity in `y`, BES(3) form, non-vacuity (packet IP3, deliverable 4)

* `condLimitFdd`: the limit functional `y ↦ E[G(A^y_{tⱼ}, ρ (A^y_{tⱼ} - y) + c B³_{tⱼ})]`;
  it is continuous in `y` (`continuous_condLimitFdd`);
* `condWalk_fdd_locUnif`: the convergence of `tendsto_condWalk_fdd` is uniform in the starting level
  `x/(σ_L√n)` on compact subsets of `(0, ∞)`;
* `tendsto_condWalk_fdd_bes`: the same with the second coordinate started at `ρ y`, i.e. the limit
  `(A^y, ρ A^y + √(1-ρ²) B³)` of the statement of Lemma 3.11;
* `exists_condWalk_fdd`: non-vacuity, the Brownian input exists.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology
open BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond
open BipolarBusemann.Infrastructure.Brownian (besProcess axisVec)

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

/-- The limit functional `y ↦ E[G(A^y_{tⱼ}, ρ (A^y_{tⱼ} - y) + c B³_{tⱼ})]`. -/
def condLimitFdd (ρ : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ≥0)
    (G : (Fin (k + 1) → ℝ × ℝ) → ℝ) (y : ℝ) : ℝ :=
  ∫ ω', G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
    ρ * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' - y) +
      Real.sqrt (1 - ρ ^ 2) * B 3 (t j) ω')) ∂P'

theorem continuous_besProcess_param {Ω : Type*} (W : Fin 3 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    Continuous fun y : ℝ ↦ besProcess W y s ω := by
  unfold besProcess axisVec
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
  refine Continuous.pow (Continuous.add ?_ continuous_const) 2
  fin_cases i <;> simp <;> fun_prop

/-- The limit functional is continuous in the starting level. -/
theorem continuous_condLimitFdd (ρ : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hm : ∀ j t, Measurable (B j t))
    {k : ℕ} (t : Fin (k + 1) → ℝ≥0) {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G)
    {C : ℝ} (hGb : ∀ z, |G z| ≤ C) : Continuous (condLimitFdd ρ P' B t G) := by
  unfold condLimitFdd
  have hA : ∀ y j, Measurable fun ω' ↦ besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' := by
    intro y j
    show Measurable fun ω' ↦ Real.sqrt (∑ i : Fin 3, (axisVec y i + B i.castSucc (t j) ω') ^ 2)
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
      (((hm _ _).const_add _).pow_const 2))
  refine continuous_of_dominated (bound := fun _ ↦ C) (fun y ↦ ?_) (fun y ↦ ?_)
    (integrable_const _) ?_
  · refine (hG.measurable.comp ?_).aestronglyMeasurable
    refine measurable_pi_iff.2 fun j ↦ ?_
    exact (hA y j).prodMk ((((hA y j).sub_const y).const_mul ρ).add ((hm 3 _).const_mul _))
  · exact Filter.Eventually.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hGb _
  · refine Filter.Eventually.of_forall fun ω' ↦ hG.comp (continuous_pi fun j ↦ ?_)
    exact (continuous_besProcess_param _ _ _).prodMk
      (((continuous_besProcess_param _ _ _).sub continuous_id).const_mul ρ |>.add continuous_const)

variable (W : Weights)

/-- **Local uniformity in `y` (deliverable 4).**  The convergence of the conditioned walk's fdd is
uniform in the starting level on compact subsets of `(0, ∞)`:
for every `ε > 0` there is `n₀` such that for all `n ≥ n₀` and all `x` with `x/(σ_L√n) ∈ K`,
`|E^_x[G(condWalk W n x · (tⱼ))] - Φ(x/(σ_L√n))| < ε`. -/
theorem condWalk_fdd_locUnif {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ j, IsPreBrownianReal (B j) P')
    (hind : iIndepFun (fun j ω t => B j t ω) P') (hm : ∀ j t, Measurable (B j t))
    {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht : StrictMono t) (ht0 : ∀ i, 0 < t i)
    {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C)
    {K : Set ℝ} (hK : IsCompact K) (hKpos : ∀ y ∈ K, 0 < y) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : ℕ, (x : ℝ) / (W.sigmaL * √(n : ℝ)) ∈ K →
      |∫ ζ, G (fun j ↦ condWalk W n x ζ (t j)) ∂(Phat W.nu Lstep x) -
        condLimitFdd W.rho P' B t G ((x : ℝ) / (W.sigmaL * √(n : ℝ)))| < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  choose nn hnn xx hxx hbad using hcon
  -- hbad : ε ≤ |...|
  have hmem : ∀ j, (xx j : ℝ) / (W.sigmaL * √(nn j : ℝ)) ∈ K := fun j ↦ hxx j
  obtain ⟨y, hyK, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hy := hKpos y hyK
  have hnφ : Tendsto (fun j ↦ nn (φ j)) atTop atTop := by
    refine tendsto_atTop_mono (fun j ↦ ?_) tendsto_id
    exact (hφ.id_le j).trans (hnn (φ j))
  have hmain := tendsto_condWalk_fdd W (fun j ↦ nn (φ j)) (fun j ↦ xx (φ j)) hnφ hy hlim B hB hind
    hm t ht ht0 hG hGb
  have hΦ := (continuous_condLimitFdd W.rho P' B hm t hG hGb).continuousAt.tendsto.comp hlim
  have h0 : Tendsto (fun j ↦ (∫ ζ, G (fun i ↦ condWalk W (nn (φ j)) (xx (φ j)) ζ (t i))
      ∂(Phat W.nu Lstep (xx (φ j)))) -
        condLimitFdd W.rho P' B t G ((xx (φ j) : ℝ) / (W.sigmaL * √(nn (φ j) : ℝ)))) atTop
      (𝓝 (condLimitFdd W.rho P' B t G y - condLimitFdd W.rho P' B t G y)) :=
    hmain.sub hΦ
  rw [sub_self] at h0
  have := (Metric.tendsto_nhds.1 h0) ε hε
  obtain ⟨j, hj⟩ := this.exists
  rw [Real.dist_eq, sub_zero] at hj
  exact absurd (hbad (φ j)) (not_le.2 hj)

/-- **V3 in the form of Lemma 3.11.**  With the second coordinate of the rescaled walk started at
`ρ y` (instead of `0`), the limit is exactly `(A^y, ρ A^y + √(1-ρ²) B³)`. -/
theorem tendsto_condWalk_fdd_bes {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (n x : ι → ℕ) (hn : Tendsto n l atTop) {y : ℝ} (hy : 0 < y)
    (hx : Tendsto (fun i ↦ (x i : ℝ) / (W.sigmaL * √(n i : ℝ))) l (𝓝 y))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ j, IsPreBrownianReal (B j) P')
    (hind : iIndepFun (fun j ω t => B j t ω) P') (hm : ∀ j t, Measurable (B j t))
    {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht : StrictMono t) (ht0 : ∀ i, 0 < t i)
    {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C) :
    Tendsto (fun i ↦ ∫ ζ, G (fun j ↦ ((condWalk W (n i) (x i) ζ (t j)).1,
        (condWalk W (n i) (x i) ζ (t j)).2 + W.rho * y)) ∂(Phat W.nu Lstep (x i))) l
      (𝓝 (∫ ω', G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
        W.rho * besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' +
          Real.sqrt (1 - W.rho ^ 2) * B 3 (t j) ω')) ∂P')) := by
  have hcont : Continuous fun z : Fin (k + 1) → ℝ × ℝ ↦
      G (fun j ↦ ((z j).1, (z j).2 + W.rho * y)) := by
    refine hG.comp (continuous_pi fun j ↦ ?_)
    exact (continuous_fst.comp (continuous_apply j)).prodMk
      ((continuous_snd.comp (continuous_apply j)).add continuous_const)
  have h := tendsto_condWalk_fdd W n x hn hy hx B hB hind hm t ht ht0 hcont
    (C := C) (fun z ↦ hGb _)
  convert h using 3
  funext ω'
  congr 1
  funext j
  refine Prod.ext rfl ?_
  simp only
  ring

/-- **Non-vacuity.**  The Brownian input of `tendsto_condWalk_fdd` exists, so the theorem is not
vacuous: there are a probability space and four independent Brownian motions (continuous paths)
for which the hypotheses hold. -/
theorem exists_condWalk_fdd_input :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B : Fin 4 → ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ j, IsPreBrownianReal (B j) P') ∧
        iIndepFun (fun j ω t => B j t ω) P' ∧ (∀ j t, Measurable (B j t)) := by
  obtain ⟨Ω', m, P', B, h1, h2, h3, -, h5, -⟩ :=
    BipolarBusemann.Infrastructure.Brownian.exists_four_independent_bm
  exact ⟨Ω', m, P', B, h1, fun j ↦ (h2 j).toIsPreBrownianReal, h3, h5⟩

end BipolarBusemann.Internal.Walk
