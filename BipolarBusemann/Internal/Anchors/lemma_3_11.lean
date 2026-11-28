/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Walk.CondIdentTransfer
public import BipolarBusemann.Internal.Walk.Lemma311Modification

/-!
# Provider for `BipolarBusemann.lemma_3_11`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_3_11.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The statement is `lemma_3_11_core` without its measurability hypothesis.  We replace `B` by a
measurable modification `B''` that agrees with `B` at all times on a measurable co-null set `G`
(`exists_measurable_modification`), apply `lemma_3_11_core` to `B''`, and transfer the conclusion
back along the almost-everywhere equality of the limit maps (`TendstoInDistribution.congr`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace BipolarBusemann.Internal

open BipolarBusemann

theorem lemma_3_11 (W : Weights) (μ : Measure (ℕ → Step)) [IsProbabilityMeasure μ]
    (hμ : IsQuadrantLaw W 0 μ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hcont : ∀ i ω, Continuous fun t => B i t ω)
    (hind : iIndepFun (fun i (ω : Ω') (t : ℝ≥0) => B i t ω) P) :
    TendstoInDistribution
      (fun (n : ℕ) (ζ : ℕ → Step) => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (diffusiveWalk W.sigmaL W.sigmaR n ζ) : UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      atTop
      (fun ω : Ω' => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (conditionedLimitPath W.rho B ω) :
        UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      (fun _ => μ) P := by
  obtain ⟨G, B'', hGm, hG0, hmeas, hcont'', heq⟩ :=
    Walk.exists_measurable_modification P B
      (fun i t => (hB i).toIsPreBrownianReal.aemeasurable t) hcont
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]; exact hG0
  have hae : ∀ i t, B i t =ᵐ[P] B'' i t := fun i t => by
    filter_upwards [hGae] with ω hω using (heq i t ω hω).symm
  have hB'' : ∀ i, IsBrownianReal (B'' i) P := fun i =>
    { toIsPreBrownianReal := (hB i).toIsPreBrownianReal.congr (hae i)
      cont := Filter.Eventually.of_forall (hcont'' i) }
  have hind'' : iIndepFun (fun i (ω : Ω') (t : ℝ≥0) => B'' i t ω) P := by
    refine hind.congr fun i => ?_
    filter_upwards [hGae] with ω hω
    funext t
    exact (heq i t ω hω).symm
  have h := Walk.lemma_3_11_core W μ hμ P B'' hB'' hcont'' hind'' hmeas
  refine h.congr (fun _ => Filter.EventuallyEq.rfl) ?_
  filter_upwards [hGae] with ω hω
  have : conditionedLimitPath W.rho B'' ω = conditionedLimitPath W.rho B ω := by
    funext t
    simp only [conditionedLimitPath, heq _ _ ω hω]
  simp only [this]

end BipolarBusemann.Internal
