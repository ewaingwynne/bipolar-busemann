/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Diffusive.instMeasurableSpaceUniformOnFunCompact
public import BipolarBusemann.Frozen.Diffusive.instBorelSpaceUniformOnFunCompact
public import BipolarBusemann.Frozen.Diffusive.diffusiveWalk
public import BipolarBusemann.Frozen.Diffusive.conditionedLimitPath
import BipolarBusemann.Internal.Anchors.lemma_3_11

/-!
# `lemma_3_11`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 3.11 (`paper.txt:L1812-1820`; S3-P7: `|ρ| < 1` is (1.3); fluctuation-design OQ1): under `P̂_{(0,0)}` (`IsQuadrantLaw W 0 μ`) the
re-scaled walk `t ↦ n^{-1/2} (L̂(⌊tn⌋)/σ_L, R̂(⌊tn⌋)/σ_R)` converges in law, in the topology of uniform convergence on compact
subsets of `[0, ∞)`, to `(A, ρ A + √(1 - ρ²) B)` with `A` a 3d Bessel process and `B` an independent standard Brownian
motion.  The limit is built on any probability space carrying four independent Brownian motions with continuous paths
(`A = √(W₁² + W₂² + W₃²)` for three of them, `B` the fourth). -/
theorem lemma_3_11 (W : Weights) (μ : Measure (ℕ → Step)) [IsProbabilityMeasure μ] (hμ : IsQuadrantLaw W 0 μ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P) (hcont : ∀ i ω, Continuous fun t => B i t ω)
    (hind : iIndepFun (fun i (ω : Ω') (t : ℝ≥0) => B i t ω) P) :
    TendstoInDistribution
      (fun (n : ℕ) (ζ : ℕ → Step) => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (diffusiveWalk W.sigmaL W.sigmaR n ζ) : UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      atTop
      (fun ω : Ω' => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (conditionedLimitPath W.rho B ω) :
        UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      (fun _ => μ) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_3_11 W μ hμ P B hB hcont hind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
