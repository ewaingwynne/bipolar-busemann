/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Markov
public import Mathlib.Probability.Martingale.OptionalStopping

/-!
# `L̂` is a submartingale with controlled growth; Doob's bound (TB2)

Under `P̂ₓ` the process `L_n = ∑_{j<n} lstep (ω j)` is a submartingale for the coordinate
filtration (`submartingale_Lsum`).  Under `P̂₀`, `E L_n ≤ 2 C_d C₀ √n` (`integral_Lsum_le`), hence
Doob's maximal inequality gives
`P̂₀[max_{j ≤ n} L_j ≥ K √n] ≤ 2 C_d C₀ / K` (`Phat_zero_max_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem integrable_lstep_eval (x j : ℕ) :
    Integrable (fun ω : ℕ → α => (lstep (ω j) : ℝ)) (Phat q lstep x) :=
  integrable_eval (integrable_lstep (q := q) (lstep := lstep)) x j

theorem integrable_Lsum (x n : ℕ) :
    Integrable (fun ω : ℕ → α => (Lsum lstep n ω : ℝ)) (Phat q lstep x) := by
  have : (fun ω : ℕ → α => (Lsum lstep n ω : ℝ)) = fun ω => ∑ j ∈ Finset.range n, (lstep (ω j) : ℝ) := by
    funext ω; simp [Lsum]
  rw [this]
  exact integrable_finsetSum _ fun j _ => integrable_lstep_eval x j

theorem condExp_lstep_step (x n : ℕ) :
    (Phat q lstep x)[fun ω : ℕ → α => (lstep (ω n) : ℝ) | (coordFiltration α) n] =ᵐ[Phat q lstep x]
      fun ω => stepMean q lstep (fun s => (lstep s : ℝ)) (level lstep x n ω) :=
  condExp_step x n (integrable_lstep (q := q) (lstep := lstep))

theorem stepMean_lstep_nonneg (l : ℕ) :
    0 ≤ stepMean q lstep (fun s => (lstep s : ℝ)) l := integral_lstep_qHat_nonneg l

theorem stepMean_lstep_le (l : ℕ) :
    stepMean q lstep (fun s => (lstep s : ℝ)) l ≤ driftConst q lstep / renewalU (q.map lstep) l :=
  integral_lstep_qHat_le l

/-- **K3 (process form).** `L̂` is a submartingale for the coordinate filtration. -/
theorem submartingale_Lsum (x : ℕ) :
    Submartingale (fun n ω => (Lsum lstep n ω : ℝ)) (coordFiltration α) (Phat q lstep x) := by
  refine submartingale_of_condExp_sub_nonneg_nat
    (fun n => stronglyMeasurable_Lsum_coord n n le_rfl) (fun n => integrable_Lsum x n) fun n => ?_
  have e : ((fun ω : ℕ → α => (Lsum lstep (n + 1) ω : ℝ)) - fun ω => (Lsum lstep n ω : ℝ)) =
      fun ω => (lstep (ω n) : ℝ) := by
    funext ω; simp [Lsum_succ]
  show 0 ≤ᵐ[Phat q lstep x] (Phat q lstep x)[(fun ω : ℕ → α => (Lsum lstep (n + 1) ω : ℝ)) -
    fun ω => (Lsum lstep n ω : ℝ) | (coordFiltration α) n]
  rw [e]
  filter_upwards [condExp_lstep_step (q := q) (lstep := lstep) x n] with ω hω
  rw [hω]; exact stepMean_lstep_nonneg _

/-- Under `P̂₀`, `L_j ≥ 0` for all `j ≤ n` almost surely. -/
theorem ae_Lsum_nonneg (n : ℕ) : ∀ᵐ ω ∂(Phat q lstep 0), ∀ j ≤ n, 0 ≤ Lsum lstep j ω := by
  have h := Phat_Eset_self (q := q) (lstep := lstep) 0 n
  have hm : MeasurableSet (Eset lstep 0 n) := measurableSet_Eset 0 n
  have : ∀ᵐ ω ∂(Phat q lstep 0), ω ∈ Eset lstep 0 n := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hm).2 h
  filter_upwards [this] with ω hω j hj
  have := hω j hj; simpa using this

theorem ae_Lsum_nonneg_all : ∀ᵐ ω ∂(Phat q lstep 0), ∀ j, 0 ≤ Lsum lstep j ω := by
  rw [ae_all_iff]; intro j
  filter_upwards [ae_Lsum_nonneg (q := q) (lstep := lstep) j] with ω hω using hω j le_rfl

/-- The positive part `max (L_n) 0`, a nonnegative submartingale. -/
def LposProc (lstep : α → ℤ) (n : ℕ) (ω : ℕ → α) : ℝ := max (Lsum lstep n ω : ℝ) 0

theorem submartingale_LposProc :
    Submartingale (LposProc lstep) (coordFiltration α) (Phat q lstep 0) := by
  have hsub := submartingale_Lsum (q := q) (lstep := lstep) 0
  have hint : ∀ n, Integrable (LposProc lstep n) (Phat q lstep 0) := fun n =>
    (integrable_Lsum 0 n).sup (integrable_const 0)
  refine submartingale_nat (fun n => ?_) hint fun n => ?_
  · have : LposProc lstep n = fun ω => (fun w : Fin n → α => max ((wordSum lstep n w : ℤ) : ℝ) 0)
        (restr n ω) := by
      funext ω; simp only [LposProc, Lsum_eq_wordSum (lstep := lstep) (le_refl n) ω]
      rfl
    rw [this]
    exact stronglyMeasurable_restr_comp (α := α) n
      (fun w : Fin n → α => max ((wordSum lstep n w : ℤ) : ℝ) 0)
  · have hae : LposProc lstep (n + 1) =ᵐ[Phat q lstep 0] fun ω => (Lsum lstep (n + 1) ω : ℝ) := by
      filter_upwards [ae_Lsum_nonneg_all (q := q) (lstep := lstep)] with ω hω
      have : (0 : ℝ) ≤ Lsum lstep (n + 1) ω := by exact_mod_cast hω _
      simp [LposProc, this]
    have hae' : LposProc lstep n =ᵐ[Phat q lstep 0] fun ω => (Lsum lstep n ω : ℝ) := by
      filter_upwards [ae_Lsum_nonneg_all (q := q) (lstep := lstep)] with ω hω
      have : (0 : ℝ) ≤ Lsum lstep n ω := by exact_mod_cast hω _
      simp [LposProc, this]
    have h1 := hsub.2.1 n (n + 1) (Nat.le_succ n)
    filter_upwards [hae', h1, condExp_congr_ae hae (m := (coordFiltration α) n)] with ω h2 h3 h4
    rw [h2, h4]
    exact h3

/-- The free walk's persistence probability in terms of `iidLaw q` and `Lsum`. -/
theorem iidLaw_nonneg_real (j : ℕ) :
    (iidLaw q {ω | ∀ i ≤ j, 0 ≤ Lsum lstep i ω}).toReal = persistProb (q.map lstep) j := by
  have hΦ : Measurable (fun (ω : ℕ → α) (i : ℕ) => lstep (ω i)) :=
    measurable_pi_iff.2 fun i => (measurable_of_countable lstep).comp (measurable_pi_apply i)
  have hmap : (iidLaw q).map (fun (ω : ℕ → α) (i : ℕ) => lstep (ω i)) =
      iidLaw (q.map lstep) := by
    unfold iidLaw
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => q) (f := fun _ => lstep)
      (fun _ => measurable_of_countable lstep)
  unfold persistProb
  rw [Measure.real, ← hmap, Measure.map_apply hΦ (measurableSet_nonnegEvent j)]
  rfl

theorem integral_inv_level (j : ℕ) :
    ∫ ω, 1 / renewalU (q.map lstep) (level lstep 0 j ω) ∂(Phat q lstep 0) =
      persistProb (q.map lstep) j := by
  have hnn : 0 ≤ᵐ[Phat q lstep 0] fun ω => 1 / renewalU (q.map lstep) (level lstep 0 j ω) :=
    Filter.Eventually.of_forall fun ω =>
      by have := one_le_renewalU (p := q.map lstep) (level lstep 0 j ω); positivity
  have hint : Integrable (fun ω => 1 / renewalU (q.map lstep) (level lstep 0 j ω))
      (Phat q lstep 0) := by
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((stronglyMeasurable_level_comp (lstep := lstep) (α := α) 0 j
        (fun l => 1 / renewalU (q.map lstep) l)).mono ((coordFiltration α).le j)).aestronglyMeasurable
    · have := one_le_renewalU (p := q.map lstep) (level lstep 0 j ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_one (by linarith)).2 this
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
  have := lintegral_Phat_zero_inv (q := q) (lstep := lstep) j
  simp only [level, Nat.cast_zero, zero_add]
  rw [this, iidLaw_nonneg_real]

theorem driftConst_nonneg : 0 ≤ driftConst q lstep :=
  integral_nonneg fun s => by positivity

theorem integral_lstep_eval_le (j : ℕ) :
    ∫ ω, (lstep (ω j) : ℝ) ∂(Phat q lstep 0) ≤ driftConst q lstep * persistProb (q.map lstep) j := by
  have h1 : ∫ ω, (lstep (ω j) : ℝ) ∂(Phat q lstep 0) =
      ∫ ω, stepMean q lstep (fun s => (lstep s : ℝ)) (level lstep 0 j ω) ∂(Phat q lstep 0) := by
    rw [← integral_condExp ((coordFiltration α).le j)]
    exact integral_congr_ae (condExp_lstep_step 0 j)
  rw [h1, ← integral_inv_level j, ← integral_const_mul]
  refine integral_mono (integrable_stepMean_level
    (integrable_lstep (q := q) (lstep := lstep)) 0 j) ?_ fun ω => ?_
  · refine Integrable.of_bound (C := |driftConst q lstep|) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((stronglyMeasurable_level_comp (lstep := lstep) (α := α) 0 j
        (fun l => driftConst q lstep * (1 / renewalU (q.map lstep) l))).mono
          ((coordFiltration α).le j)).aestronglyMeasurable
    · have := one_le_renewalU (p := q.map lstep) (level lstep 0 j ω)
      have h2 : 1 / renewalU (q.map lstep) (level lstep 0 j ω) ≤ 1 :=
        (div_le_one (by linarith)).2 this
      have h3 : 0 ≤ 1 / renewalU (q.map lstep) (level lstep 0 j ω) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
      exact mul_le_of_le_one_right (abs_nonneg _) h2
  · have := stepMean_lstep_le (q := q) (lstep := lstep) (level lstep 0 j ω)
    simpa [div_eq_mul_inv] using this

/-- **TB2 (growth).** `E⁰ L_n ≤ 2 C_d C₀ √n`. -/
theorem integral_Lsum_le (n : ℕ) :
    ∫ ω, (Lsum lstep n ω : ℝ) ∂(Phat q lstep 0) ≤
      2 * driftConst q lstep * persistConst (q.map lstep) * √n := by
  have e : (fun ω : ℕ → α => (Lsum lstep n ω : ℝ)) = fun ω => ∑ j ∈ Finset.range n, (lstep (ω j) : ℝ) := by
    funext ω; simp [Lsum]
  rw [e, integral_finsetSum _ fun j _ => integrable_lstep_eval 0 j]
  calc ∑ j ∈ Finset.range n, ∫ ω, (lstep (ω j) : ℝ) ∂(Phat q lstep 0)
      ≤ ∑ j ∈ Finset.range n, driftConst q lstep * persistProb (q.map lstep) j :=
        Finset.sum_le_sum fun j _ => integral_lstep_eval_le j
    _ = driftConst q lstep * ∑ j ∈ Finset.range n, persistProb (q.map lstep) j := by
        rw [Finset.mul_sum]
    _ ≤ driftConst q lstep * (2 * persistConst (q.map lstep) * √n) :=
        mul_le_mul_of_nonneg_left (sum_persistProb_le n) driftConst_nonneg
    _ = _ := by ring

/-- **TB2 (Doob).** For `ε > 0`: `ε · P̂₀[∃ j ≤ n, L_j ≥ ε] ≤ E⁰ L_n`. -/
theorem Phat_zero_max_mul_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ε * (Phat q lstep 0 {ω | ∃ j ≤ n, ε ≤ (Lsum lstep j ω : ℝ)}).toReal ≤
      ∫ ω, (Lsum lstep n ω : ℝ) ∂(Phat q lstep 0) := by
  have hnn : (0 : ℕ → (ℕ → α) → ℝ) ≤ LposProc lstep := fun k ω => le_max_right _ _
  have h : ENNReal.ofNNReal ⟨ε, hε.le⟩ * Phat q lstep 0 {ω | ε ≤
      (range (n + 1)).sup' nonempty_range_add_one fun k => LposProc lstep k ω} ≤
      ENNReal.ofReal (∫ ω in {ω | ε ≤
      (range (n + 1)).sup' nonempty_range_add_one fun k => LposProc lstep k ω},
        LposProc lstep n ω ∂(Phat q lstep 0)) :=
    maximal_ineq (submartingale_LposProc (q := q) (lstep := lstep)) hnn (ε := ⟨ε, hε.le⟩) n
  have hset : {ω : ℕ → α | ε ≤
      (range (n + 1)).sup' nonempty_range_add_one fun k => LposProc lstep k ω} =
      {ω | ∃ j ≤ n, ε ≤ (Lsum lstep j ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, LposProc, le_max_iff]
    constructor
    · rintro ⟨j, hj, h1 | h1⟩
      · exact ⟨j, by omega, h1⟩
      · exact absurd h1 (not_le.2 hε)
    · rintro ⟨j, hj, h1⟩
      exact ⟨j, by omega, Or.inl h1⟩
  rw [hset] at h
  have hpos : ∫ ω in {ω | ∃ j ≤ n, ε ≤ (Lsum lstep j ω : ℝ)}, LposProc lstep n ω ∂(Phat q lstep 0) ≤
      ∫ ω, (Lsum lstep n ω : ℝ) ∂(Phat q lstep 0) := by
    refine (setIntegral_le_integral (submartingale_LposProc.2.2 n) (Filter.Eventually.of_forall
      fun ω => le_max_right _ _)).trans ?_
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [ae_Lsum_nonneg_all (q := q) (lstep := lstep)] with ω hω
    have : (0 : ℝ) ≤ Lsum lstep n ω := by exact_mod_cast hω _
    simp [LposProc, this]
  have h2 := h.trans (ENNReal.ofReal_le_ofReal hpos)
  have h3 : ENNReal.ofReal ε * Phat q lstep 0 {ω | ∃ j ≤ n, ε ≤ (Lsum lstep j ω : ℝ)} ≤
      ENNReal.ofReal (∫ ω, (Lsum lstep n ω : ℝ) ∂(Phat q lstep 0)) := by
    have e : ENNReal.ofNNReal ⟨ε, hε.le⟩ = ENNReal.ofReal ε := by
      rw [ENNReal.ofReal]; congr 1; ext; simp [hε.le]; rfl
    rwa [e] at h2
  have hI : 0 ≤ ∫ ω, (Lsum lstep n ω : ℝ) ∂(Phat q lstep 0) :=
    integral_nonneg_of_ae (by
      filter_upwards [ae_Lsum_nonneg_all (q := q) (lstep := lstep)] with ω hω
      simp only [Pi.zero_apply]; exact_mod_cast hω n)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal hI] at this

/-- **TB2.** `P̂₀[max_{j ≤ n} L_j ≥ K √n] ≤ 2 C_d C₀ / K` for `n ≥ 1`, `K > 0`. -/
theorem Phat_zero_max_le {n : ℕ} (hn : 1 ≤ n) {K : ℝ} (hK : 0 < K) :
    (Phat q lstep 0 {ω | ∃ j ≤ n, K * √n ≤ (Lsum lstep j ω : ℝ)}).toReal ≤
      2 * driftConst q lstep * persistConst (q.map lstep) / K := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h := Phat_zero_max_mul_le (q := q) (lstep := lstep) n (mul_pos hK hs)
  have h2 := h.trans (integral_Lsum_le (q := q) (lstep := lstep) n)
  rw [le_div_iff₀ hK]
  nlinarith [mul_pos hK hs, ENNReal.toReal_nonneg (a := Phat q lstep 0 {ω | ∃ j ≤ n, K * √n ≤ (Lsum lstep j ω : ℝ)})]

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
