module

public import BipolarBusemann.Infrastructure.Walk.Donsker.Cylinder
public import BipolarBusemann.Infrastructure.Walk.Donsker.TightSet
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Convergence in distribution in `C(ℝ≥0, ℝ × ℝ)` from tightness and fdd convergence

If the laws of random continuous paths `Φ n` are tight and every finite-dimensional marginal
(over a monotone grid starting at `0`) converges in distribution to the corresponding marginal of a
random continuous path `Z`, then `Φ n → Z` in distribution in the compact-open topology.
Proof: Prokhorov gives subsequential limits, finite-dimensional marginals identify them
(`ext_of_gridVec`), and the subsequence principle concludes.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'}

/-- **Convergence in `C(ℝ≥0, ℝ × ℝ)` from tightness and finite-dimensional convergence.** -/
theorem tendstoInDistribution_of_tight_fdd [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Φ : ℕ → Ω → C(ℝ≥0, ℝ × ℝ)) (hΦ : ∀ n, Measurable (Φ n)) (Z : Ω' → C(ℝ≥0, ℝ × ℝ))
    (hZ : Measurable Z) (htight : IsTightMeasureSet {μ | ∃ n, μ = P.map (Φ n)})
    (hfdd : ∀ (k : ℕ) (t : ℕ → ℝ≥0), Monotone t → t 0 = 0 →
      TendstoInDistribution (fun n ω ↦ gridVec k t (Φ n ω)) atTop
        (fun ω ↦ gridVec k t (Z ω)) (fun _ ↦ P) P') :
    TendstoInDistribution Φ atTop Z (fun _ ↦ P) P' := by
  refine ⟨fun n ↦ (hΦ n).aemeasurable, hZ.aemeasurable, ?_⟩
  set μ : ℕ → ProbabilityMeasure C(ℝ≥0, ℝ × ℝ) := fun n ↦ ⟨P.map (Φ n), inferInstance⟩ with hμ
  set ν : ProbabilityMeasure C(ℝ≥0, ℝ × ℝ) := ⟨P'.map Z, inferInstance⟩ with hν
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hcomp : IsCompact (closure (range μ)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert htight using 1
    ext m
    simp only [mem_ofPred_eq, hμ]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, rfl⟩
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := μ ∘ ns)
    (fun n ↦ subset_closure ⟨ns n, rfl⟩)
  refine ⟨φ, ?_⟩
  suffices a = ν by
    rw [← this]; exact hlim
  -- identify `a` through its finite-dimensional marginals
  have hcontG : ∀ (k : ℕ) (t : ℕ → ℝ≥0), Continuous (gridVec (E := ℝ × ℝ) k t) :=
    fun k t ↦ continuous_pi fun j ↦ continuous_eval_const _
  have hmeasG : ∀ (k : ℕ) (t : ℕ → ℝ≥0), Measurable (gridVec (E := ℝ × ℝ) k t) :=
    fun k t ↦ measurable_gridVec_aux k t
  have key : ∀ (k : ℕ) (t : ℕ → ℝ≥0), Monotone t → t 0 = 0 →
      (a : Measure C(ℝ≥0, ℝ × ℝ)).map (gridVec k t) = P'.map (fun ω ↦ gridVec k t (Z ω)) := by
    intro k t ht ht0
    have h1 := (hfdd k t ht ht0).tendsto
    have h2 : Tendsto (fun n ↦ (μ n).map (gridVec k t)) atTop
        (𝓝 (⟨P'.map (fun ω ↦ gridVec k t (Z ω)), inferInstance⟩ :
          ProbabilityMeasure (Fin k → ℝ × ℝ))) := by
      refine h1.congr fun n ↦ ?_
      refine Subtype.ext ?_
      show P.map (fun ω ↦ gridVec k t (Φ n ω)) = (P.map (Φ n)).map (gridVec k t)
      rw [Measure.map_map (hmeasG k t) (hΦ n)]
      rfl
    have h3 := ((ProbabilityMeasure.continuous_map (hcontG k t)).tendsto a).comp hlim
    have h4 : Tendsto (fun n ↦ (μ (ns (φ n))).map (gridVec k t)) atTop
        (𝓝 (⟨P'.map (fun ω ↦ gridVec k t (Z ω)), inferInstance⟩ :
          ProbabilityMeasure (Fin k → ℝ × ℝ))) :=
      h2.comp (hns.comp hφ.tendsto_atTop)
    have := tendsto_nhds_unique h3 h4
    have := congrArg (fun m : ProbabilityMeasure (Fin k → ℝ × ℝ) ↦ m.toMeasure) this
    simpa using this
  have : (a : Measure C(ℝ≥0, ℝ × ℝ)) = P'.map Z := by
    refine ext_of_gridVec fun k t ht ht0 ↦ ?_
    rw [key k t ht ht0, Measure.map_map (hmeasG k t) hZ]
    rfl
  exact Subtype.ext (by simpa [hν] using this)

end BipolarBusemann.Infrastructure.Walk.Donsker
