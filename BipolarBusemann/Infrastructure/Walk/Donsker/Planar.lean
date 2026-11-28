module

public import BipolarBusemann.Infrastructure.Walk.Donsker.Fdd
public import BipolarBusemann.Infrastructure.Walk.Donsker.Osc
public import Mathlib.Probability.Moments.Covariance

/-!
# Planar (two-coordinate) form of the free Donsker theorem
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Variance of a linear combination of two square integrable variables. -/
theorem variance_linComb [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (a b : ℝ) :
    Var[fun ω ↦ a * X ω + b * Y ω; P] =
      a ^ 2 * Var[X; P] + b ^ 2 * Var[Y; P] + 2 * a * b * cov[X, Y; P] := by
  have hXm := hX.aemeasurable
  have hYm := hY.aemeasurable
  have h1 : MemLp (fun ω ↦ a * X ω) 2 P := hX.const_mul a
  have h2 : MemLp (fun ω ↦ b * Y ω) 2 P := hY.const_mul b
  have e : (fun ω ↦ a * X ω + b * Y ω) = (fun ω ↦ a * X ω) + (fun ω ↦ b * Y ω) := rfl
  rw [← covariance_self (X := fun ω ↦ a * X ω + b * Y ω)
    ((hXm.const_mul a).add (hYm.const_mul b)), e,
    covariance_add_left h1 h2 (h1.add h2), covariance_add_right h1 h1 h2,
    covariance_add_right h2 h1 h2]
  simp only [covariance_const_mul_left, covariance_const_mul_right, covariance_self hXm,
    covariance_self hYm]
  rw [covariance_comm (X := Y) (Y := X)]
  ring

/-- The `EuclideanSpace ℝ (Fin 2)`-valued step `(X i, Y i)`. -/
noncomputable def planarVec (X Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![X i ω, Y i ω]

theorem inner_planarVec (x y : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    ⟪(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)), g⟫ = x * g 0 + y * g 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem continuous_planarMk : Continuous fun p : ℝ × ℝ ↦
    (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)) := by
  fun_prop

variable {X Y : ℕ → Ω → ℝ}

theorem memLp_planarVec [IsProbabilityMeasure P] (hX : AEMeasurable (X 0) P)
    (hY : AEMeasurable (Y 0) P) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P) :
    MemLp (planarVec X Y 0) 2 P := by
  have hm : AEStronglyMeasurable (planarVec X Y 0) P :=
    (continuous_planarMk.measurable.comp_aemeasurable (hX.prodMk hY)).aestronglyMeasurable
  refine (hX2.norm.add hY2.norm).mono' hm ?_
  refine Eventually.of_forall fun ω ↦ ?_
  simp only [planarVec, Pi.add_apply, norm_norm, Real.norm_eq_abs]
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (X 0 ω), abs_nonneg (Y 0 ω), sq_abs (X 0 ω), sq_abs (Y 0 ω)]

theorem integral_planarVec [IsProbabilityMeasure P] (hX : AEMeasurable (X 0) P)
    (hY : AEMeasurable (Y 0) P) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hX0 : P[X 0] = 0) (hY0 : P[Y 0] = 0) : P[planarVec X Y 0] = 0 := by
  have hint := (memLp_planarVec hX hY hX2 hY2).integrable (by norm_num)
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [← integral_inner hint, inner_zero_right]
  have e : (fun ω ↦ ⟪g, planarVec X Y 0 ω⟫) = fun ω ↦ g 0 * X 0 ω + g 1 * Y 0 ω := by
    ext ω
    rw [real_inner_comm, planarVec, inner_planarVec]
    ring
  rw [e, integral_add ((hX2.integrable (by norm_num)).const_mul _)
    ((hY2.integrable (by norm_num)).const_mul _), integral_const_mul, integral_const_mul, hX0,
    hY0]
  simp

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Finite-dimensional convergence for a planar i.i.d. walk (IP1a).**  The pairs `(X i, Y i)` are
i.i.d. and centred with finite second moments.  If `G` is a centred Gaussian vector in
`(ℝ × ℝ)^k` with independent blocks of covariance `(t_{j+1} - t_j) Σ`, where `Σ` is the covariance
of `(X 0, Y 0)` (stated through the law of every linear functional of `G`), then the vector of
increments `n^{-1/2} (∑_{⌊n t_j⌋ ≤ i < ⌊n t_{j+1}⌋} X i, ∑ Y i)` converges in distribution to `G`. -/
theorem planar_tendstoInDistribution_increments [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : P[X 0] = 0) (hY0 : P[Y 0] = 0) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P)
    {t : ℕ → ℝ} (ht : Monotone t) (ht0 : 0 ≤ t 0) {k : ℕ} {G : Ω' → Fin k → ℝ × ℝ}
    (hGm : AEMeasurable G P')
    (hG : ∀ g : Fin k → ℝ × ℝ, HasLaw
      (fun ω ↦ ∑ j : Fin k, ((g j).1 * (G ω j).1 + (g j).2 * (G ω j).2))
      (gaussianReal 0 (∑ j : Fin k, (t (j + 1) - t j) *
        ((g j).1 ^ 2 * Var[X 0; P] + (g j).2 ^ 2 * Var[Y 0; P] +
          2 * (g j).1 * (g j).2 * cov[X 0, Y 0; P])).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω (j : Fin k) ↦
        ((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico ⌊(n : ℝ) * t j⌋₊ ⌊(n : ℝ) * t (j + 1)⌋₊, X i ω,
         (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico ⌊(n : ℝ) * t j⌋₊ ⌊(n : ℝ) * t (j + 1)⌋₊, Y i ω))
      atTop G (fun _ ↦ P) P' := by
  have hXm : AEMeasurable (X 0) P := hX2.aemeasurable
  have hYm : AEMeasurable (Y 0) P := hY2.aemeasurable
  have hξind : iIndepFun (planarVec X Y) P :=
    hindep.comp (fun _ p ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ continuous_planarMk.measurable)
  have hξid : ∀ i, IdentDistrib (planarVec X Y i) (planarVec X Y 0) P P := fun i ↦
    (hident i).comp (u := fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)))
      continuous_planarMk.measurable
  have hmem := memLp_planarVec hXm hYm hX2 hY2
  have hmean := integral_planarVec hXm hYm hX2 hY2 hX0 hY0
  let GE : Ω' → Fin k → EuclideanSpace ℝ (Fin 2) := fun ω j ↦
    (WithLp.toLp 2 ![(G ω j).1, (G ω j).2] : EuclideanSpace ℝ (Fin 2))
  have hGEm : AEMeasurable GE P' := by
    refine aemeasurable_pi_iff.2 fun j ↦ ?_
    exact continuous_planarMk.measurable.comp_aemeasurable
      ((measurable_pi_apply j).comp_aemeasurable hGm)
  have hmain := tendstoInDistribution_increments (P' := P') hξind hξid hmean hmem ht ht0
    (G := GE) hGEm ?_
  · have hc : Continuous fun x : Fin k → EuclideanSpace ℝ (Fin 2) ↦
        (fun j ↦ (x j 0, x j 1) : Fin k → ℝ × ℝ) := by fun_prop
    have := hmain.continuous_comp hc
    refine (this.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_))
    · funext j
      simp [increment, planarVec, Finset.sum_apply]
    · funext j
      simp [GE]
  · intro g
    have hv : ∀ j : Fin k, Var[fun ω ↦ ⟪planarVec X Y 0 ω, g j⟫; P] =
        (g j 0) ^ 2 * Var[X 0; P] + (g j 1) ^ 2 * Var[Y 0; P] +
          2 * (g j 0) * (g j 1) * cov[X 0, Y 0; P] := by
      intro j
      have e : (fun ω ↦ ⟪planarVec X Y 0 ω, g j⟫) = fun ω ↦ g j 0 * X 0 ω + g j 1 * Y 0 ω := by
        ext ω
        rw [planarVec, inner_planarVec]
        ring
      rw [e, variance_linComb hX2 hY2]
    have := hG (fun j ↦ (g j 0, g j 1))
    simp_rw [hv]
    have e1 : (fun ω ↦ ∑ j : Fin k, ⟪GE ω j, g j⟫) =
        fun ω ↦ ∑ j : Fin k, ((g j 0) * (G ω j).1 + (g j 1) * (G ω j).2) := by
      ext ω
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [GE]
      rw [inner_planarVec]
      ring
    rw [e1]
    exact this

theorem oscEvent_mono {ξ : ℕ → Ω → ℝ} {n : ℕ} {T ε δ δ' : ℝ} (h : δ ≤ δ') :
    oscEvent ξ n T δ ε ⊆ oscEvent ξ n T δ' ε := by
  rintro ω ⟨s, hs, t, ht, hd, hlt⟩
  exact ⟨s, hs, t, ht, hd.trans h, hlt⟩

/-- **Oscillation bound for a planar i.i.d. walk (IP1b).**  The oscillation modulus of the pair of
rescaled step paths (sup distance on `ℝ × ℝ`) on `[0, T]` is small at small scales, uniformly in
large `n`. -/
theorem planar_exists_delta_oscillation [IsProbabilityMeasure P]
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : P[X 0] = 0) (hY0 : P[Y 0] = 0) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P)
    {T ε η : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      P {ω | ∃ s ∈ Set.Icc (0 : ℝ) T, ∃ t ∈ Set.Icc (0 : ℝ) T, |s - t| ≤ δ ∧
        ε < dist (walkPath X n ω t, walkPath Y n ω t) (walkPath X n ω s, walkPath Y n ω s)} ≤
        ENNReal.ofReal η := by
  have hXi : iIndepFun X P := hindep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hYi : iIndepFun Y P := hindep.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  have hXid : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    (hident i).comp (u := fun p : ℝ × ℝ ↦ p.1) measurable_fst
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (hident i).comp (u := fun p : ℝ × ℝ ↦ p.2) measurable_snd
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨δ1, hδ1, h1⟩ := exists_delta_oscEvent_le hXm hXi hXid hX0 hX2 hT hε hη2
  obtain ⟨δ2, hδ2, h2⟩ := exists_delta_oscEvent_le hYm hYi hYid hY0 hY2 hT hε hη2
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  have hsub : {ω | ∃ s ∈ Set.Icc (0 : ℝ) T, ∃ t ∈ Set.Icc (0 : ℝ) T, |s - t| ≤ min δ1 δ2 ∧
        ε < dist (walkPath X n ω t, walkPath Y n ω t) (walkPath X n ω s, walkPath Y n ω s)} ⊆
      oscEvent X n T δ1 ε ∪ oscEvent Y n T δ2 ε := by
    rintro ω ⟨s, hs, t, ht, hd, hlt⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, lt_max_iff] at hlt
    rcases hlt with h | h
    · exact Or.inl ⟨s, hs, t, ht, hd.trans (min_le_left _ _), h⟩
    · exact Or.inr ⟨s, hs, t, ht, hd.trans (min_le_right _ _), h⟩
  calc _ ≤ P (oscEvent X n T δ1 ε ∪ oscEvent Y n T δ2 ε) := measure_mono hsub
    _ ≤ P (oscEvent X n T δ1 ε) + P (oscEvent Y n T δ2 ε) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hn1 hn2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add hη2.le hη2.le]; ring_nf

/-- Increments of the rescaled step path are block sums. -/
theorem walkPath_sub_eq (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    walkPath ξ n ω t - walkPath ξ n ω s =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico ⌊(n : ℝ) * s⌋₊ ⌊(n : ℝ) * t⌋₊, ξ i ω := by
  have hle : ⌊(n : ℝ) * s⌋₊ ≤ ⌊(n : ℝ) * t⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))
  rw [walkPath, walkPath, ← mul_sub, Finset.sum_Ico_eq_sub _ hle]

end BipolarBusemann.Infrastructure.Walk.Donsker
