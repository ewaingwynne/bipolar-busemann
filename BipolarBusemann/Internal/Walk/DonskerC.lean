module

public import BipolarBusemann.Internal.Walk.Donsker
public import BipolarBusemann.Infrastructure.Walk.Donsker.ConvWalk

/-!
# The free Donsker theorem for the frozen walk in `C(ℝ≥0, ℝ × ℝ)` (packet IP1c)

Instantiation of `tendstoInDistribution_polyWalk` to the normalised coordinates of the increments
of the frozen walk under `W.lawN`.  The polygonal path `polyDiffusive W n ζ` interpolates linearly
the rescaled walk `diffusiveWalk σ_L σ_R n ζ`; it differs from it by at most one rescaled
increment (`polyDiffusive_sub_diffusiveWalk_le`), and the maximum of these is `o(1)` in
probability (`tendsto_measure_polyDiffusive_sub`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.Donsker

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

/-- The polygonal interpolation of the rescaled frozen walk `diffusiveWalk σ_L σ_R n ζ`, as a
continuous path `ℝ≥0 → ℝ × ℝ`. -/
def polyDiffusive (n : ℕ) (ζ : ℕ → Step) : C(ℝ≥0, ℝ × ℝ) :=
  polyWalk (normStepX W) (normStepY W) n ζ

theorem polyDiffusive_apply (n : ℕ) (ζ : ℕ → Step) (t : ℝ≥0) :
    polyDiffusive W n ζ t = (polyFun (fun i ↦ normStepX W i ζ) n (t : ℝ),
      polyFun (fun i ↦ normStepY W i ζ) n (t : ℝ)) := rfl

theorem polyDiffusive_zero (n : ℕ) (ζ : ℕ → Step) : polyDiffusive W n ζ 0 = 0 :=
  polyWalk_zero _ _ n ζ

theorem measurable_polyDiffusive (n : ℕ) : Measurable (polyDiffusive W n) :=
  measurable_polyWalk (measurable_normStepX W) (measurable_normStepY W) n

/-- The polygonal and the step path of the frozen walk are uniformly close on `[0, T]` in
probability: for every `ε > 0`, `W.lawN {sup_{t ≤ T} dist(poly, step) ≥ ε} → 0`. -/
theorem tendsto_measure_polyDiffusive_sub {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ W.lawN {ζ | ∃ t ∈ Set.Icc (0 : ℝ) T,
      ε ≤ dist (polyDiffusive W n ζ t.toNNReal)
        (diffusiveWalk W.sigmaL W.sigmaR n ζ t.toNNReal)}) atTop (𝓝 0) := by
  have h := tendsto_measure_poly_sub_walk (P := W.lawN) (X := normStepX W) (Y := normStepY W)
    (identDistrib_normStepXY W) (memLp_normStepX W) (memLp_normStepY W) hT hε
  refine h.congr fun n ↦ ?_
  congr 1
  ext ζ
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  rw [polyDiffusive_apply, diffusiveWalk_eq, Real.coe_toNNReal _ ht.1]

/-- **The free Donsker theorem for the frozen walk, in `C(ℝ≥0, ℝ × ℝ)`.**  For every continuous
process `Z` with `Z 0 = 0` a.s. whose increments over every monotone grid are jointly Gaussian
with independent blocks of covariance `(t_{j+1} - t_j) [[1, ρ], [ρ, 1]]`, the polygonal
interpolation `polyDiffusive W n` of the rescaled walk converges in distribution to `Z` under
`W.lawN`, in the compact-open topology. -/
theorem tendstoInDistribution_polyDiffusive {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → C(ℝ≥0, ℝ × ℝ)} (hZm : Measurable Z)
    (hZ0 : ∀ᵐ ω ∂P', Z ω 0 = 0)
    (hZ : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ (k : ℕ) (g : Fin k → ℝ × ℝ), HasLaw
      (fun ω ↦ ∑ j : Fin k, ((g j).1 * (Z ω (t (j + 1)) - Z ω (t j)).1 +
        (g j).2 * (Z ω (t (j + 1)) - Z ω (t j)).2))
      (gaussianReal 0 (∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
        ((g j).1 ^ 2 + 2 * W.rho * (g j).1 * (g j).2 + (g j).2 ^ 2)).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) (ζ : ℕ → Step) ↦ polyDiffusive W n ζ) atTop Z
      (fun _ ↦ W.lawN) P' := by
  refine tendstoInDistribution_polyWalk (P := W.lawN) (X := normStepX W) (Y := normStepY W)
    (measurable_normStepX W) (measurable_normStepY W) (iIndepFun_normStepXY W)
    (identDistrib_normStepXY W) (integral_normStepX W) (integral_normStepY W)
    (memLp_normStepX W) (memLp_normStepY W) hZm hZ0 fun t ht k g ↦ ?_
  have h := hZ t ht k g
  rw [variance_normStepX, variance_normStepY, covariance_normStepXY]
  have hs : ∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
      ((g j).1 ^ 2 * 1 + (g j).2 ^ 2 * 1 + 2 * (g j).1 * (g j).2 * W.rho) =
      ∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
        ((g j).1 ^ 2 + 2 * W.rho * (g j).1 * (g j).2 + (g j).2 ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs]
  exact h

end BipolarBusemann.Internal.Walk

end
