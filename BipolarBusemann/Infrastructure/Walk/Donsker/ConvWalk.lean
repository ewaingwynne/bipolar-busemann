module

public import BipolarBusemann.Infrastructure.Walk.Donsker.Conv
public import BipolarBusemann.Infrastructure.Walk.Donsker.TightWalk

/-!
# The free Donsker theorem in `C(ℝ≥0, ℝ × ℝ)` (packet IP1c)

For an i.i.d. centred square-integrable planar sequence `(X i, Y i)`, the polygonal walk
`polyWalk X Y n` converges in distribution, in the compact-open topology of `C(ℝ≥0, ℝ × ℝ)`, to
every continuous process `Z` with `Z 0 = 0` a.s. and Gaussian increments of covariance
`(t - s) Σ`, `Σ = [[Var X₀, Cov(X₀,Y₀)], [Cov(X₀,Y₀), Var Y₀]]` (finite-dimensional hypothesis
`hZ`, the same form as in the finite-dimensional theorem of IP1a).

Route: finite-dimensional convergence of the step path (IP1a, cumulative sums), Slutsky to the
polygonal path (`tendsto_measure_poly_sub_walk`), tightness (`isTightMeasureSet_polyWalk`),
`tendstoInDistribution_of_tight_fdd`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

/-- The cumulative-sum map `(x_j) ↦ (∑_{l ≤ j} x_l)_j` on `(ℝ × ℝ)^k`. -/
@[expose] def cumIncr {k : ℕ} (x : Fin k → ℝ × ℝ) : Fin k → ℝ × ℝ :=
  fun j ↦ ∑ l ∈ Finset.univ.filter (· ≤ j), x l

theorem continuous_cumIncr {k : ℕ} : Continuous (cumIncr (k := k)) := by
  unfold cumIncr
  fun_prop

theorem sum_filter_le_sub_aux {k : ℕ} (f : ℕ → ℝ × ℝ) (j : Fin k) :
    ∑ l ∈ Finset.univ.filter (· ≤ j), (f ((l : ℕ) + 1) - f l) = f ((j : ℕ) + 1) - f 0 := by
  have h1 : ∑ l ∈ Finset.univ.filter (· ≤ j), (f ((l : ℕ) + 1) - f l) =
      ∑ l : Fin k, if (l : ℕ) ≤ j then (f ((l : ℕ) + 1) - f l) else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ ↦ if_congr Fin.val_fin_le.symm rfl rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun l ↦ if l ≤ (j : ℕ) then (f (l + 1) - f l) else 0) k,
    ← Finset.sum_filter]
  have : Finset.filter (fun l ↦ l ≤ (j : ℕ)) (Finset.range k) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    have := j.2
    omega
  rw [this, Finset.sum_range_sub]

theorem walkPath_zero {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : walkPath ξ n ω 0 = 0 := by
  simp [walkPath]

section generic

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {X Y : ℕ → Ω → ℝ}

/-- Finite-dimensional convergence of the step path to the values of `Z`. -/
theorem tendstoInDistribution_walk_values [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : P[X 0] = 0) (hY0 : P[Y 0] = 0) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P)
    {Z : Ω' → C(ℝ≥0, ℝ × ℝ)} (hZm : Measurable Z) (hZ0 : ∀ᵐ ω ∂P', Z ω 0 = 0)
    (hZ : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ (k : ℕ) (g : Fin k → ℝ × ℝ), HasLaw
      (fun ω ↦ ∑ j : Fin k, ((g j).1 * (Z ω (t (j + 1)) - Z ω (t j)).1 +
        (g j).2 * (Z ω (t (j + 1)) - Z ω (t j)).2))
      (gaussianReal 0 (∑ j : Fin k, (((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ)) *
        ((g j).1 ^ 2 * Var[X 0; P] + (g j).2 ^ 2 * Var[Y 0; P] +
          2 * (g j).1 * (g j).2 * cov[X 0, Y 0; P])).toNNReal) P')
    {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0) (k : ℕ) :
    TendstoInDistribution
      (fun (n : ℕ) ω (j : Fin k) ↦ (walkPath X n ω (t (j + 1) : ℝ), walkPath Y n ω (t (j + 1) : ℝ)))
      atTop (fun ω j ↦ Z ω (t (j + 1))) (fun _ ↦ P) P' := by
  have htR : Monotone fun j ↦ ((t j : ℝ≥0) : ℝ) := fun a b h ↦ NNReal.coe_le_coe.2 (ht h)
  set G : Ω' → Fin k → ℝ × ℝ := fun ω j ↦ Z ω (t (j + 1)) - Z ω (t j) with hG
  have hGm : AEMeasurable G P' := by
    refine (Measurable.of_eval fun j ↦ ?_).aemeasurable
    exact ((ContinuousMap.measurable_eval (t ((j : ℕ) + 1))).comp hZm).sub
      ((ContinuousMap.measurable_eval (t j)).comp hZm)
  have hinc := planar_tendstoInDistribution_increments (P := P) (P' := P') (X := X) (Y := Y)
    hindep hident hX0 hY0 hX2 hY2 htR (by simp [ht0]) hGm (fun g ↦ hZ t ht k g)
  have hcomp := hinc.continuous_comp (continuous_cumIncr (k := k))
  refine hcomp.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
  · funext j
    simp only [Function.comp, cumIncr]
    have e : ∀ l : Fin k, (((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico ⌊(n : ℝ) * (t l : ℝ)⌋₊
        ⌊(n : ℝ) * (t ((l : ℕ) + 1) : ℝ)⌋₊, X i ω,
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico ⌊(n : ℝ) * (t l : ℝ)⌋₊
        ⌊(n : ℝ) * (t ((l : ℕ) + 1) : ℝ)⌋₊, Y i ω) : ℝ × ℝ) =
        (fun m : ℕ ↦ (walkPath X n ω (t m : ℝ), walkPath Y n ω (t m : ℝ))) ((l : ℕ) + 1) -
        (fun m : ℕ ↦ (walkPath X n ω (t m : ℝ), walkPath Y n ω (t m : ℝ))) l := by
      intro l
      simp only [Prod.mk_sub_mk]
      rw [walkPath_sub_eq _ n ω (NNReal.coe_nonneg _) (htR (Nat.le_succ _)),
        walkPath_sub_eq _ n ω (NNReal.coe_nonneg _) (htR (Nat.le_succ _))]
    simp only [e]
    rw [sum_filter_le_sub_aux (fun m : ℕ ↦ (walkPath X n ω (t m : ℝ), walkPath Y n ω (t m : ℝ))) j,
      ht0]
    simp [walkPath_zero]
  · filter_upwards [hZ0] with ω hω
    funext j
    simp only [Function.comp, cumIncr, hG]
    have := sum_filter_le_sub_aux (k := k) (fun m : ℕ ↦ Z ω (t m)) j
    rw [ht0, hω] at this
    simpa using this

/-- Finite-dimensional convergence of the polygonal path to the values of `Z`. -/
theorem tendstoInDistribution_poly_values [IsProbabilityMeasure P] [IsProbabilityMeasure P']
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
          2 * (g j).1 * (g j).2 * cov[X 0, Y 0; P])).toNNReal) P')
    {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0) (k : ℕ) :
    TendstoInDistribution
      (fun (n : ℕ) ω (j : Fin k) ↦ polyWalk X Y n ω (t (j + 1)))
      atTop (fun ω j ↦ Z ω (t (j + 1))) (fun _ ↦ P) P' := by
  have hstep := tendstoInDistribution_walk_values hindep hident hX0 hY0 hX2 hY2 hZm hZ0 hZ ht ht0 k
  refine tendstoInDistribution_of_tendstoInMeasure_sub (X := fun (n : ℕ) ω (j : Fin k) ↦
      (walkPath X n ω (t (j + 1) : ℝ), walkPath Y n ω (t (j + 1) : ℝ)))
    (fun (n : ℕ) ω (j : Fin k) ↦ polyWalk X Y n ω (t (j + 1))) _ hstep ?_ ?_
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hlim := tendsto_measure_poly_sub_walk hident hX2 hY2 (T := ((t k : ℝ≥0) : ℝ))
      (NNReal.coe_nonneg _) hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n ↦ zero_le)
      (fun n ↦ measure_mono ?_)
    intro ω hω
    simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω
    by_contra hcon
    simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hcon
    have hlt : ‖fun j : Fin k ↦ polyWalk X Y n ω (t (j + 1)) -
        (walkPath X n ω (t (j + 1) : ℝ), walkPath Y n ω (t (j + 1) : ℝ))‖ < ε := by
      rw [pi_norm_lt_iff hε]
      intro j
      have hj : (t ((j : ℕ) + 1) : ℝ) ≤ ((t k : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 (ht (by have := j.2; omega))
      have := hcon (t ((j : ℕ) + 1) : ℝ) ⟨NNReal.coe_nonneg _, hj⟩
      rwa [← dist_eq_norm]
    exact absurd hω (not_le.2 hlt)
  · intro n
    refine Measurable.aemeasurable (Measurable.of_eval fun j ↦ ?_)
    exact (ContinuousMap.measurable_eval _).comp (measurable_polyWalk hXm hYm n)

/-- **Free Donsker theorem in `C(ℝ≥0, ℝ × ℝ)`.**  The polygonal rescaled walk of an i.i.d. centred
square-integrable planar sequence converges in distribution, in the compact-open topology, to every
continuous process `Z` with `Z 0 = 0` a.s. and Gaussian independent increments of covariance
`(t - s) Σ` (`hZ`, in the form of finite-dimensional Cramér–Wold). -/
theorem tendstoInDistribution_polyWalk [IsProbabilityMeasure P] [IsProbabilityMeasure P']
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
    TendstoInDistribution (fun (n : ℕ) ω ↦ polyWalk X Y n ω) atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_of_tight_fdd (fun n ↦ polyWalk X Y n)
    (fun n ↦ measurable_polyWalk hXm hYm n) Z hZm
    (isTightMeasureSet_polyWalk hXm hYm hindep hident hX0 hY0 hX2 hY2)
    fun k t ht ht0 ↦ tendstoInDistribution_poly_values hXm hYm hindep hident hX0 hY0 hX2 hY2 hZm hZ0
      hZ ht ht0 k

end generic

end BipolarBusemann.Infrastructure.Walk.Donsker
