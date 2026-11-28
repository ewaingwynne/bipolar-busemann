module

public import BipolarBusemann.Internal.Walk.CondIdentMain
public import BipolarBusemann.Internal.Walk.DonskerCStep
public import BipolarBusemann.Internal.Walk.Lemmas
public import BipolarBusemann.Internal.Walk.QuadrantLaw

/-!
# Transfer of the conditioned Donsker theorem to the carrier of Lemma 3.11 (packet IP5/IP6)

The step path `diffusiveWalk` is the polygon `polyDiffusive` read at the knot `⌊n t⌋/n`
(`diffusiveWalk_eq_poly_knot`), so the two paths are uniformly `ε`-close on `[0, N]` only on the
oscillation event with scale `1/n`; its `P̂₀`-probability tends to `0`
(`tendsto_measure_poly_sub_step_Phat`, from `exists_delta_polyOsc_Phat0`).  The non-separable
Slutsky lemma `tendstoInDistribution_of_tendsto_dist` then gives
`tendstoInDistribution_diffusiveWalk_Phat`, and `lemma_3_11_core` is the statement of the frozen
anchor `lemma_3_11` for Brownian motions with measurable coordinates (`hm`; the anchor does not assume
`hm`, which must be recovered by the assembly IP6).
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

theorem diffusiveWalk_eq_poly_knot {n : ℕ} (hn : 0 < n) (ζ : ℕ → Step) (t : ℝ≥0) :
    diffusiveWalk W.sigmaL W.sigmaR n ζ t = polyDiffusive W n ζ (polyKnot n ⌊(n : ℝ) * (t : ℝ)⌋₊) := by
  rw [polyDiffusive_knot W hn, diffusiveWalk, ← floor_nnreal_mul, Lsum_Lstep, Lsum_Rstep]

/-- Polygon and step path are uniformly close in `P̂₀`-probability (via the oscillation bound). -/
theorem tendsto_measure_poly_sub_step_Phat {N : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => Phat W.nu Lstep 0 {ζ | ∃ x : ℝ≥0, x ≤ N ∧
      δ ≤ dist (diffusiveWalk W.sigmaL W.sigmaR n ζ x) (polyDiffusive W n ζ x)}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε' hε' => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε' := by
    rcases eq_or_ne ε' ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' hne, by rw [ENNReal.ofReal_toReal hne]⟩
  obtain ⟨δ₁, hδ₁, hosc⟩ := exists_delta_polyOsc_Phat0 W N (half_pos hδ) hη
  filter_upwards [eventually_ge_atTop (⌈1 / δ₁⌉₊ + 1)] with n hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hδn : 1 / (n : ℝ) ≤ δ₁ := by
    have h1 : 1 / δ₁ ≤ n := by
      have := Nat.le_ceil (1 / δ₁)
      have h2 : ((⌈1 / δ₁⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h2; linarith
    rw [div_le_iff₀ hnR]
    rw [div_le_iff₀ hδ₁] at h1
    linarith
  refine le_trans (measure_mono ?_) ((hosc n).trans hηε)
  rintro ζ ⟨x, hx, hxd⟩
  refine ⟨polyKnot n ⌊(n : ℝ) * (x : ℝ)⌋₊, x, (polyKnot_floor_le hnpos x).trans hx, hx, ?_, ?_⟩
  · rw [dist_comm]; exact (dist_polyKnot_floor hnpos x).trans hδn
  · rw [diffusiveWalk_eq_poly_knot W hnpos ζ x] at hxd
    rw [dist_comm]
    exact lt_of_lt_of_le (by linarith) hxd

/-- **Transfer to the carrier of Lemma 3.11.**  Under `P̂_{(0,0)}`, the step path `diffusiveWalk`, as an
element of `UniformOnFun ℝ≥0 (ℝ × ℝ) {K | IsCompact K}` (frozen Borel structure), converges in
distribution to `conditionedLimitPath`. -/
theorem tendstoInDistribution_diffusiveWalk_Phat {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ j, IsPreBrownianReal (B j) P') (hind : iIndepFun (fun j ω t => B j t ω) P')
    (hm : ∀ j t, Measurable (B j t)) (hcont : ∀ j ω, Continuous fun t => B j t ω) :
    TendstoInDistribution
      (fun (n : ℕ) (ζ : ℕ → Step) => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (diffusiveWalk W.sigmaL W.sigmaR n ζ) : UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      atTop
      (fun ω : Ω' => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (conditionedLimitPath W.rho B ω) :
        UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      (fun _ => Phat W.nu Lstep 0) P' := by
  have hι : Continuous (ContinuousMap.toUniformOnFunIsCompact :
      C(ℝ≥0, ℝ × ℝ) → CompactUniformPaths) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isInducing.continuous
  have hpoly := (tendstoInDistribution_polyDiffusive_Phat W B hB hind hm hcont).continuous_comp hι
  have hc : Measurable fun (ζ : ℕ → Step) (i : ℕ) => (normStepX W i ζ, normStepY W i ζ) :=
    Measurable.of_eval fun i ↦ (measurable_normStepX W i).prodMk (measurable_normStepY W i)
  have hstep_eq : ∀ n ζ, (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
      (diffusiveWalk W.sigmaL W.sigmaR n ζ) : CompactUniformPaths) =
      UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (stepPair n fun i ↦ (normStepX W i ζ, normStepY W i ζ)) := by
    intro n ζ
    rw [← stepPathU_normStep_eq W n ζ]
    rfl
  have hpoly_eq : ∀ n ζ, (ContinuousMap.toUniformOnFunIsCompact (polyDiffusive W n ζ) :
      CompactUniformPaths) =
      UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (polyPair n fun i ↦ (normStepX W i ζ, normStepY W i ζ)) := fun n ζ ↦ rfl
  let _ := pathsMetric
  refine tendstoInDistribution_of_tendsto_dist (X := fun n ζ ↦
      (ContinuousMap.toUniformOnFunIsCompact (polyDiffusive W n ζ) : CompactUniformPaths))
    (Y := fun n ζ ↦ (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (diffusiveWalk W.sigmaL W.sigmaR n ζ) : CompactUniformPaths))
    (Z := fun ω ↦ (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
      (conditionedLimitPath W.rho B ω) : CompactUniformPaths)) ?_ ?_ ?_ ?_
  · exact hpoly
  · intro n
    simp_rw [hstep_eq]
    exact ((continuous_stepPair n).measurable.comp hc).aemeasurable
  · intro n
    simp_rw [hstep_eq, hpoly_eq]
    have hcont' : Continuous fun a : ℕ → ℝ × ℝ ↦ dist
        (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (stepPair n a) : CompactUniformPaths)
        (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (polyPair n a) : CompactUniformPaths) :=
      (continuous_stepPair n).dist (continuous_polyPair n)
    exact (hcont'.measurable.comp hc).aemeasurable
  · intro ε hε
    obtain ⟨N, δ, hδ, hsmall⟩ := exists_sup_lt_imp_dist_lt hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_poly_sub_step_Phat W (N := N) hδ) (fun n ↦ zero_le) (fun n ↦ measure_mono ?_)
    intro ζ hζ
    simp only [Set.mem_ofPred_eq] at hζ
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hcon
    have := hsmall (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (diffusiveWalk W.sigmaL W.sigmaR n ζ))
      (ContinuousMap.toUniformOnFunIsCompact (polyDiffusive W n ζ)) (fun x hx ↦ by
        have h1 := hcon x (by exact_mod_cast hx)
        exact h1)
    exact absurd hζ (not_le.2 this)

/-- **Lemma 3.11 for measurable Brownian motions** (the statement of the frozen anchor
`lemma_3_11`, with the extra measurability `hm` of the coordinates, which the anchor does not
assume). -/
theorem lemma_3_11_core (μ : Measure (ℕ → Step)) [IsProbabilityMeasure μ] (hμ : IsQuadrantLaw W 0 μ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hcont : ∀ i ω, Continuous fun t => B i t ω)
    (hind : iIndepFun (fun i (ω : Ω') (t : ℝ≥0) => B i t ω) P) (hm : ∀ j t, Measurable (B j t)) :
    TendstoInDistribution
      (fun (n : ℕ) (ζ : ℕ → Step) => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (diffusiveWalk W.sigmaL W.sigmaR n ζ) : UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      atTop
      (fun ω : Ω' => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (conditionedLimitPath W.rho B ω) :
        UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      (fun _ => μ) P := by
  have hμeq : μ = Phat W.nu Lstep 0 :=
    (existsUnique_isQuadrantLaw W 0).unique ⟨inferInstance, hμ⟩
      ⟨inferInstance, isQuadrantLaw_Phat W 0⟩
  subst hμeq
  exact tendstoInDistribution_diffusiveWalk_Phat W B (fun j => (hB j).toIsPreBrownianReal) hind hm hcont

end BipolarBusemann.Internal.Walk
