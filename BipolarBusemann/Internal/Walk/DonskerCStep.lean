module

public import BipolarBusemann.Internal.Walk.DonskerC
public import BipolarBusemann.Infrastructure.Walk.Donsker.ConvStep
public import BipolarBusemann.Frozen.Diffusive.instMeasurableSpaceUniformOnFunCompact
public import BipolarBusemann.Frozen.Diffusive.instBorelSpaceUniformOnFunCompact

/-!
# The free Donsker theorem for the frozen step path, in the carrier of Lemma 3.11

`diffusiveWalk σ_L σ_R n ζ`, viewed in `UniformOnFun ℝ≥0 (ℝ × ℝ) {K | IsCompact K}` with its
Borel σ-algebra (the frozen instances), converges in distribution under `W.lawN` to every
continuous process `Z` with `Z 0 = 0` a.s. and the Gaussian increments of IP1a.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.Donsker

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

theorem stepPathU_normStep_eq (n : ℕ) (ζ : ℕ → Step) :
    stepPathU (normStepX W) (normStepY W) n ζ = (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
      (diffusiveWalk W.sigmaL W.sigmaR n ζ) : UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}) := by
  unfold stepPathU
  congr 1
  funext t
  rw [diffusiveWalk_eq]

/-- **The free Donsker theorem for `diffusiveWalk`, in the carrier of Lemma 3.11.** -/
theorem tendstoInDistribution_diffusiveWalk_uniformOnFun {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → C(ℝ≥0, ℝ × ℝ)} (hZm : Measurable Z)
    (hZ0 : ∀ᵐ ω ∂P', Z ω 0 = 0)
    (hZ : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ (k : ℕ) (g : Fin k → ℝ × ℝ), HasLaw
      (fun ω ↦ ∑ j : Fin k, ((g j).1 * (Z ω (t (j + 1)) - Z ω (t j)).1 +
        (g j).2 * (Z ω (t (j + 1)) - Z ω (t j)).2))
      (gaussianReal 0 (∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
        ((g j).1 ^ 2 + 2 * W.rho * (g j).1 * (g j).2 + (g j).2 ^ 2)).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ζ : ℕ → Step) ↦ (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (diffusiveWalk W.sigmaL W.sigmaR n ζ) :
          UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      atTop
      (fun ω ↦ (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (Z ω) :
        UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      (fun _ ↦ W.lawN) P' := by
  have h := tendstoInDistribution_stepPathU (P := W.lawN) (X := normStepX W) (Y := normStepY W)
    (measurable_normStepX W) (measurable_normStepY W) (iIndepFun_normStepXY W)
    (identDistrib_normStepXY W) (integral_normStepX W) (integral_normStepY W)
    (memLp_normStepX W) (memLp_normStepY W) hZm hZ0 fun t ht k g ↦ by
      have h := hZ t ht k g
      rw [variance_normStepX, variance_normStepY, covariance_normStepXY]
      have hs : ∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
          ((g j).1 ^ 2 * 1 + (g j).2 ^ 2 * 1 + 2 * (g j).1 * (g j).2 * W.rho) =
          ∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
            ((g j).1 ^ 2 + 2 * W.rho * (g j).1 * (g j).2 + (g j).2 ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs]
      exact h
  have e : (fun (n : ℕ) (ζ : ℕ → Step) ↦ stepPathU (normStepX W) (normStepY W) n ζ) =
      fun (n : ℕ) (ζ : ℕ → Step) ↦ (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (diffusiveWalk W.sigmaL W.sigmaR n ζ) :
          UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}) := by
    funext n ζ
    exact stepPathU_normStep_eq W n ζ
  rw [e] at h
  exact h

end BipolarBusemann.Internal.Walk

end
