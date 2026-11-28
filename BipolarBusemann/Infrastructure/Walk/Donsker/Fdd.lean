module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.CramerWold
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import BipolarBusemann.Infrastructure.Walk.Donsker.Block

/-!
# Finite-dimensional convergence for an i.i.d. walk (packet IP1a)

For an i.i.d. sequence `ξ` of centred, square integrable vectors in a finite-dimensional real inner
product space `E`, the increments `n^{-1/2} ∑_{⌊n t_j⌋ ≤ i < ⌊n t_{j+1}⌋} ξ i` over a time grid `t`
converge jointly in distribution to a centred Gaussian vector with independent blocks of covariance
`(t_{j+1} - t_j) Cov ξ₀`.

Route: characteristic function of the sum over disjoint blocks (independence), block CLT
(`Block.lean`), Lévy convergence for each scalar projection, Cramér–Wold on `PiLp 2 (Fin k → E)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Real RealInnerProductSpace

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
variable {ξ : ℕ → Ω → E}

omit [FiniteDimensional ℝ E] in
theorem identDistrib_inner (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (g : E) (i : ℕ) :
    IdentDistrib (fun ω ↦ ⟪ξ i ω, g⟫) (fun ω ↦ ⟪ξ 0 ω, g⟫) P P :=
  (hident i).comp (u := fun x ↦ ⟪x, g⟫) (by fun_prop)

/-- Characteristic function of a sum over pairwise disjoint blocks of an i.i.d. sequence, each
block projected on its own direction. -/
theorem charFun_map_sum_blocks (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) {k : ℕ} (B : Fin k → Finset ℕ)
    (hB : Pairwise (Function.onFun Disjoint B)) (g : Fin k → E) (c u : ℝ) :
    charFun (P.map (fun ω ↦ c * ∑ j, ∑ i ∈ B j, ⟪ξ i ω, g j⟫)) u =
      ∏ j, (charFun (P.map (fun ω ↦ ⟪ξ 0 ω, g j⟫)) (c * u)) ^ (B j).card := by
  classical
  have mξ : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (hident i).aemeasurable_fst
  let ι := Σ j : Fin k, ↥(B j)
  have hinj : Function.Injective (fun p : ι ↦ p.2.1) := by
    rintro ⟨j, i, hi⟩ ⟨j', i', hi'⟩ h
    simp only at h
    subst h
    have : j = j' := by
      by_contra hne
      exact Finset.disjoint_left.1 (hB hne) hi hi'
    subst this
    rfl
  have hind : iIndepFun (fun (p : ι) ω ↦ ⟪ξ p.2.1 ω, g p.1⟫) P := by
    have h1 := hindep.precomp hinj
    exact h1.comp (fun p x ↦ ⟪x, g p.1⟫) (fun p ↦ by fun_prop)
  have hmeas : ∀ p : ι, AEMeasurable (fun ω ↦ ⟪ξ p.2.1 ω, g p.1⟫) P :=
    fun p ↦ (mξ p.2.1).inner aemeasurable_const
  have hsum : (fun ω ↦ ∑ j, ∑ i ∈ B j, ⟪ξ i ω, g j⟫) = fun ω ↦ ∑ p : ι, ⟪ξ p.2.1 ω, g p.1⟫ := by
    ext ω
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Finset.sum_coe_sort (B j) (fun i ↦ ⟪ξ i ω, g j⟫)).symm
  have h1 := hind.charFun_map_fun_sum_eq_prod hmeas
  have h1' := congrFun h1 (c * u)
  rw [Finset.prod_apply] at h1'
  rw [charFun_map_mul_comp, hsum, h1']
  · rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_congr rfl (fun (i : B j) _ ↦ by
      rw [(identDistrib_inner hident (g j) i.1).map_eq])]
    simp
  · exact Finset.aemeasurable_fun_sum _ fun j _ ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦
      (mξ i).inner aemeasurable_const

/-- The increment of the normalised walk over the time interval `[t j, t (j+1)]`:
`n^{-1/2} ∑_{⌊n t_j⌋ ≤ i < ⌊n t_{j+1}⌋} ξ i`. -/
@[expose] noncomputable def increment (ξ : ℕ → Ω → E) (t : ℕ → ℝ) (n j : ℕ) (ω : Ω) : E :=
  (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.Ico ⌊(n : ℝ) * t j⌋₊ ⌊(n : ℝ) * t (j + 1)⌋₊, ξ i ω

theorem floor_blocks_disjoint {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ) {k : ℕ} :
    Pairwise (Function.onFun Disjoint
      (fun j : Fin k ↦ Finset.Ico ⌊(n : ℝ) * t j⌋₊ ⌊(n : ℝ) * t (j + 1)⌋₊)) := by
  intro j j' hjj'
  rcases lt_or_gt_of_ne hjj' with h | h
  · refine Finset.disjoint_left.2 fun i hi hi' ↦ ?_
    simp only [Finset.mem_Ico] at hi hi'
    have : ⌊(n : ℝ) * t (j + 1)⌋₊ ≤ ⌊(n : ℝ) * t j'⌋₊ := by
      apply Nat.floor_le_floor
      exact mul_le_mul_of_nonneg_left (ht (by exact_mod_cast h)) (Nat.cast_nonneg _)
    omega
  · refine Finset.disjoint_left.2 fun i hi hi' ↦ ?_
    simp only [Finset.mem_Ico] at hi hi'
    have : ⌊(n : ℝ) * t (j' + 1)⌋₊ ≤ ⌊(n : ℝ) * t j⌋₊ := by
      apply Nat.floor_le_floor
      exact mul_le_mul_of_nonneg_left (ht (by exact_mod_cast h)) (Nat.cast_nonneg _)
    omega

theorem tendsto_floor_block_div {t : ℕ → ℝ} (ht : Monotone t) (h0 : 0 ≤ t 0) (j : ℕ) :
    Tendsto (fun n : ℕ ↦
      ((⌊(n : ℝ) * t (j + 1)⌋₊ - ⌊(n : ℝ) * t j⌋₊ : ℕ) : ℝ) / n) atTop
      (𝓝 (t (j + 1) - t j)) := by
  have hnn : ∀ i, 0 ≤ t i := fun i ↦ h0.trans (ht (Nat.zero_le i))
  have key : ∀ i, Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * t i⌋₊ : ℝ) / n) atTop (𝓝 (t i)) := by
    intro i
    have := (tendsto_nat_floor_mul_div_atTop (hnn i)).comp tendsto_natCast_atTop_atTop
    refine this.congr fun n ↦ ?_
    simp [Function.comp, mul_comm]
  have := (key (j + 1)).sub (key j)
  refine this.congr fun n ↦ ?_
  have hle : ⌊(n : ℝ) * t j⌋₊ ≤ ⌊(n : ℝ) * t (j + 1)⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left (ht (Nat.le_succ j)) (Nat.cast_nonneg _))
  rw [Nat.cast_sub hle, sub_div]

variable [IsProbabilityMeasure P]

omit [MeasurableSpace E] [BorelSpace E] in
theorem integral_inner_zero (h0 : P[ξ 0] = 0) (h2 : MemLp (ξ 0) 2 P) (g : E) :
    P[fun ω ↦ ⟪ξ 0 ω, g⟫] = 0 := by
  have e : (fun ω ↦ ⟪ξ 0 ω, g⟫) = fun ω ↦ ⟪g, ξ 0 ω⟫ := by
    ext ω; exact real_inner_comm _ _
  rw [e]
  change ∫ ω, ⟪g, ξ 0 ω⟫ ∂P = 0
  rw [integral_inner (h2.integrable (by norm_num)), h0]
  simp

/-- Convergence of the characteristic function of a projected increment vector. -/
theorem tendsto_charFun_increments (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h0 : P[ξ 0] = 0) (h2 : MemLp (ξ 0) 2 P)
    {t : ℕ → ℝ} (ht : Monotone t) (ht0 : 0 ≤ t 0) {k : ℕ} (g : Fin k → E) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map (fun ω ↦ ∑ j : Fin k, ⟪increment ξ t n j ω, g j⟫)) u)
      atTop (𝓝 (Complex.exp (-((∑ j : Fin k, (t (j + 1) - t j) *
        P[fun ω ↦ ⟪ξ 0 ω, g j⟫ ^ 2]) * u ^ 2 / 2 : ℝ)))) := by
  have heq : ∀ n : ℕ, charFun (P.map (fun ω ↦ ∑ j : Fin k, ⟪increment ξ t n j ω, g j⟫)) u =
      ∏ j : Fin k, (charFun (P.map (fun ω ↦ ⟪ξ 0 ω, g j⟫)) ((√(n : ℝ))⁻¹ * u)) ^
        (⌊(n : ℝ) * t (j + 1)⌋₊ - ⌊(n : ℝ) * t j⌋₊) := by
    intro n
    have := charFun_map_sum_blocks hindep hident
      (fun j : Fin k ↦ Finset.Ico ⌊(n : ℝ) * t j⌋₊ ⌊(n : ℝ) * t (j + 1)⌋₊)
      (floor_blocks_disjoint ht n) g (√(n : ℝ))⁻¹ u
    simp only [Nat.card_Ico] at this
    rw [← this]
    congr 2
    ext ω
    simp [increment, sum_inner, inner_smul_left, Finset.mul_sum]
  simp_rw [heq]
  have hlim : ∀ j : Fin k, Tendsto (fun n : ℕ ↦
      (charFun (P.map (fun ω ↦ ⟪ξ 0 ω, g j⟫)) ((√(n : ℝ))⁻¹ * u)) ^
        (⌊(n : ℝ) * t (j + 1)⌋₊ - ⌊(n : ℝ) * t j⌋₊)) atTop
      (𝓝 (Complex.exp (-((t (j + 1) - t j) * P[fun ω ↦ ⟪ξ 0 ω, g j⟫ ^ 2] * u ^ 2 / 2 : ℝ)))) := by
    intro j
    exact tendsto_charFun_pow_block ((hident 0).aemeasurable_fst.inner aemeasurable_const)
      (integral_inner_zero h0 h2 (g j)) (h2.inner_const (g j)) _
      (tendsto_floor_block_div ht ht0 j)  u
  have := tendsto_finsetProd Finset.univ (fun j _ ↦ hlim j)
  convert this using 2
  rw [← Complex.exp_sum]
  congr 1
  simp [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Finite-dimensional convergence of the increments (IP1a).**  Let `ξ` be i.i.d. centred square
integrable vectors in a finite-dimensional inner product space and `t` a monotone time grid with
`t 0 ≥ 0`.  If `G` is a centred Gaussian vector whose `j`-th block has covariance
`(t (j+1) - t j) · Cov ξ₀` and the blocks are independent (expressed by the variance of every
projection `∑ j ⟪G j, g j⟫`), then the increment vector
`(n^{-1/2} ∑_{⌊n t_j⌋ ≤ i < ⌊n t_{j+1}⌋} ξ i)_{j<k}` converges in distribution to `G`. -/
theorem tendstoInDistribution_increments (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h0 : P[ξ 0] = 0) (h2 : MemLp (ξ 0) 2 P)
    {t : ℕ → ℝ} (ht : Monotone t) (ht0 : 0 ≤ t 0) {k : ℕ} {G : Ω' → Fin k → E}
    (hGm : AEMeasurable G P')
    (hG : ∀ g : Fin k → E, HasLaw (fun ω ↦ ∑ j : Fin k, ⟪G ω j, g j⟫)
      (gaussianReal 0 (∑ j : Fin k, (t (j + 1) - t j) *
        Var[fun ω ↦ ⟪ξ 0 ω, g j⟫; P]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω (j : Fin k) ↦ increment ξ t n j ω) atTop G
      (fun _ ↦ P) P' := by
  have mξ : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (hident i).aemeasurable_fst
  have mV : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ (WithLp.toLp 2 (fun j : Fin k ↦ increment ξ t n j ω) :
        PiLp 2 (fun _ : Fin k ↦ E))) P := by
    intro n
    refine (PiLp.continuous_toLp 2 _).aemeasurable.comp_aemeasurable ?_
    refine aemeasurable_pi_iff.2 fun j ↦ ?_
    unfold increment
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ mξ i).const_smul _
  have mG : AEMeasurable (fun ω ↦ (WithLp.toLp 2 (G ω) : PiLp 2 (fun _ : Fin k ↦ E))) P' :=
    (PiLp.continuous_toLp 2 _).aemeasurable.comp_aemeasurable hGm
  have hCW : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (WithLp.toLp 2 (fun j : Fin k ↦ increment ξ t n j ω) :
        PiLp 2 (fun _ : Fin k ↦ E))) atTop
      (fun ω ↦ (WithLp.toLp 2 (G ω) : PiLp 2 (fun _ : Fin k ↦ E))) (fun _ ↦ P) P' := by
    refine (tendstoInDistribution_iff_tendstoInDistribution_inner mG mV).2 fun g ↦ ?_
    rw [MeasureTheory.tendstoInDistribution_iff_tendsto_charFun (fun n ↦ (mV n).inner aemeasurable_const)
      (mG.inner aemeasurable_const)]
    intro u
    have hvar : ∀ j : Fin k, Var[fun ω ↦ ⟪ξ 0 ω, g j⟫; P] = P[fun ω ↦ ⟪ξ 0 ω, g j⟫ ^ 2] := by
      intro j
      exact variance_of_integral_eq_zero ((mξ 0).inner aemeasurable_const)
        (integral_inner_zero h0 h2 (g j))
    have hQ : 0 ≤ ∑ j : Fin k, (t (j + 1) - t j) * P[fun ω ↦ ⟪ξ 0 ω, g j⟫ ^ 2] := by
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.2 (ht (Nat.le_succ _))) ?_
      exact integral_nonneg fun ω ↦ sq_nonneg _
    have hL := tendsto_charFun_increments hindep hident h0 h2 ht ht0 (fun j ↦ g j) u
    have hlaw := (hG g).map_eq
    simp_rw [hvar] at hlaw
    have hR : charFun (P'.map (fun ω ↦ ⟪(WithLp.toLp 2 (G ω) : PiLp 2 (fun _ : Fin k ↦ E)), g⟫))
        u = Complex.exp (-((∑ j : Fin k, (t (j + 1) - t j) *
          P[fun ω ↦ ⟪ξ 0 ω, g j⟫ ^ 2]) * u ^ 2 / 2 : ℝ)) := by
      have e : (fun ω ↦ ⟪(WithLp.toLp 2 (G ω) : PiLp 2 (fun _ : Fin k ↦ E)), g⟫) =
          fun ω ↦ ∑ j : Fin k, ⟪G ω j, g j⟫ := by
        ext ω; simp [PiLp.inner_apply]
      rw [e, hlaw, charFun_gaussianReal]
      congr 1
      rw [Real.coe_toNNReal _ hQ]
      push_cast
      ring
    rw [hR]
    simpa [PiLp.inner_apply] using hL
  have := hCW.continuous_comp (g := fun x : PiLp 2 (fun _ : Fin k ↦ E) ↦ (WithLp.ofLp x : Fin k → E))
    (by fun_prop)
  exact this

end BipolarBusemann.Infrastructure.Walk.Donsker
