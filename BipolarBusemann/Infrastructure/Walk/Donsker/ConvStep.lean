module

public import BipolarBusemann.Infrastructure.Walk.Donsker.ConvWalk
public import BipolarBusemann.Infrastructure.Walk.Donsker.ConvSlutsky
public import BipolarBusemann.Infrastructure.Walk.Donsker.ConvStepMaps

/-!
# The step-path form of the free Donsker theorem

Convergence in distribution of the rescaled step path in
`CompactUniformPaths = UniformOnFun ℝ≥0 (ℝ × ℝ) {K | IsCompact K}` (the carrier of Lemma 3.11), with
any `MeasurableSpace` and `BorelSpace` structure on it (the frozen Borel instance is one).  The
route: polygonal path (`tendstoInDistribution_polyWalk`) pushed forward by the continuous map
`C(ℝ≥0, ℝ × ℝ) → CompactUniformPaths`, then the non-separable Slutsky lemma
`tendstoInDistribution_of_tendsto_dist` with the pseudo-metric `pathsMetric`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {X Y : ℕ → Ω → ℝ}

/-- The step path of the increment sequence `(X i, Y i)` as an element of the path space. -/
@[expose] noncomputable def stepPathU (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : CompactUniformPaths :=
  UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
    (fun t : ℝ≥0 ↦ (walkPath X n ω (t : ℝ), walkPath Y n ω (t : ℝ)))

/-- **The free Donsker theorem for the step path** (carrier of Lemma 3.11). -/
theorem tendstoInDistribution_stepPathU [MeasurableSpace CompactUniformPaths]
    [BorelSpace CompactUniformPaths] [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : P[X 0] = 0) (hY0 : P[Y 0] = 0) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P)
    {Z : Ω' → C(ℝ≥0, ℝ × ℝ)} (hZm : Measurable Z) (hZ0 : ∀ᵐ ω ∂P', Z ω 0 = 0)
    (hZ : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ (k : ℕ) (g : Fin k → ℝ × ℝ), HasLaw
      (fun ω ↦ ∑ j : Fin k, ((g j).1 * (Z ω (t (j + 1)) - Z ω (t j)).1 +
        (g j).2 * (Z ω (t (j + 1)) - Z ω (t j)).2))
      (gaussianReal 0 (∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
        ((g j).1 ^ 2 * Var[X 0; P] + (g j).2 ^ 2 * Var[Y 0; P] +
          2 * (g j).1 * (g j).2 * cov[X 0, Y 0; P])).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ stepPathU X Y n ω) atTop
      (fun ω ↦ (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (Z ω) : CompactUniformPaths))
      (fun _ ↦ P) P' := by
  have hι : Continuous (ContinuousMap.toUniformOnFunIsCompact :
      C(ℝ≥0, ℝ × ℝ) → CompactUniformPaths) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isInducing.continuous
  have hpoly := (tendstoInDistribution_polyWalk hXm hYm hindep hident hX0 hY0 hX2 hY2 hZm hZ0
    hZ).continuous_comp hι
  -- the coordinates map
  have hc : Measurable fun ω i ↦ (X i ω, Y i ω) :=
    Measurable.of_eval fun i ↦ (hXm i).prodMk (hYm i)
  have hstep_eq : ∀ n ω, stepPathU X Y n ω =
      UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (stepPair n fun i ↦ (X i ω, Y i ω)) :=
    fun n ω ↦ rfl
  have hpoly_eq : ∀ n ω, (ContinuousMap.toUniformOnFunIsCompact (polyWalk X Y n ω) :
      CompactUniformPaths) =
      UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (polyPair n fun i ↦ (X i ω, Y i ω)) :=
    fun n ω ↦ rfl
  letI := pathsMetric
  refine tendstoInDistribution_of_tendsto_dist (X := fun n ω ↦
      (ContinuousMap.toUniformOnFunIsCompact (polyWalk X Y n ω) : CompactUniformPaths))
    (Y := fun n ω ↦ stepPathU X Y n ω) (Z := fun ω ↦ (UniformOnFun.ofFun
      {K : Set ℝ≥0 | IsCompact K} (Z ω) : CompactUniformPaths)) hpoly ?_ ?_ ?_
  · intro n
    simp_rw [hstep_eq]
    exact ((continuous_stepPair n).measurable.comp hc).aemeasurable
  · intro n
    simp_rw [hstep_eq, hpoly_eq]
    have hcont : Continuous fun a : ℕ → ℝ × ℝ ↦ dist
        (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (stepPair n a) : CompactUniformPaths)
        (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (polyPair n a) : CompactUniformPaths) :=
      (continuous_stepPair n).dist (continuous_polyPair n)
    exact (hcont.measurable.comp hc).aemeasurable
  · intro ε hε
    obtain ⟨N, δ, hδ, hsmall⟩ := exists_sup_lt_imp_dist_lt hε
    have hlim := tendsto_measure_poly_sub_walk hident hX2 hY2 (T := (N : ℝ)) (Nat.cast_nonneg N) hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n ↦ zero_le)
      (fun n ↦ measure_mono ?_)
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_contra hcon
    simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hcon
    have := hsmall (stepPathU X Y n ω)
      (ContinuousMap.toUniformOnFunIsCompact (polyWalk X Y n ω)) (fun x hx ↦ by
        have h1 := hcon (x : ℝ) ⟨NNReal.coe_nonneg x, by exact_mod_cast hx⟩
        rw [dist_comm] at h1
        exact h1)
    exact absurd hω (not_le.2 this)

end BipolarBusemann.Infrastructure.Walk.Donsker
