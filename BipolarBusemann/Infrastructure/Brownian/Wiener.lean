module

public import BipolarBusemann.Infrastructure.Brownian.LevyCiesielski
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
Vendored from the author's directed-distance-ust project (`DirectedUST/Infrastructure/Brownian/Wiener.lean`,
commit 49cf5c9); only the namespace and module paths were changed (see PROVENANCE.md).

# Wiener measure on `ℝ≥0`

Gluing countably many independent copies of the Lévy–Ciesielski process on `[0,1]`
(`LevyCiesielski.lean`) gives a Brownian motion indexed by `ℝ≥0`:
`wB (k + u) = ∑_{j<k} W^{(j)}_1 + W^{(k)}_u` for `u ∈ [0,1]`, realized on
`WSpace = ℕ → LCSpace` with `wMeasure = ⊗_j lcMeasure`.  We prove:

* `continuous_wB`: every path is continuous on `ℝ≥0`, and `wB 0 = 0`;
* `hasLaw_wB_comb`: finite linear combinations `∑ a_i wB (τ_i)` are centered Gaussian with the
  Brownian variance `∑∑ a_i a_j min τ_i τ_j`;
* `isBrownianReal_wB`: `wB` is a Brownian motion in the sense of Mathlib's `IsBrownianReal`;
* `exists_wiener`: Wiener measure on the space `ContPath` of continuous paths `ℝ≥0 → ℝ`
  (see the docstring of `exists_wiener` for why the carrier is the subtype of continuous paths);
* `IsBrownianRealOn` and `IsBrownianReal.isBrownianRealOn`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Finset
open scoped ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- The sample space of the glued process: one Lévy–Ciesielski coefficient family per unit
interval. -/
abbrev WSpace : Type := ℕ → LCSpace

/-- The product of countably many copies of `lcMeasure`. -/
noncomputable def wMeasure : Measure WSpace := Measure.infinitePi fun _ : ℕ => lcMeasure

instance : IsProbabilityMeasure wMeasure := by unfold wMeasure; infer_instance

lemma hasLaw_wCoord (j : ℕ) : HasLaw (fun ω : WSpace => ω j) lcMeasure wMeasure :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => lcMeasure) j).hasLaw

lemma lcB_zero (ω : LCSpace) : lcB 0 ω = 0 := by
  by_cases hω : ω ∈ lcGood
  · have h0 : ∀ m, lcSum m 0 ω = 0 := by
      intro m
      simp [lcSum, lcPartialSum, schauder, tentFn_eq_zero_of_not_mem]
    have := tendsto_lcSum hω 0
    simp only [h0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  · simp [lcB, Set.indicator_of_notMem hω]

/-- The partial glued process using the first `N` unit intervals. -/
noncomputable def wbSum (N : ℕ) (t : ℝ) (ω : WSpace) : ℝ :=
  ∑ j ∈ range N, lcB (unitClamp (t - j)) (ω j)

/-- The glued process: `wB t ω = ∑_{j ≤ ⌊t⌋} W^{(j)}_{clamp(t - j)}`. -/
noncomputable def wB (t : ℝ≥0) (ω : WSpace) : ℝ := wbSum (⌊(t : ℝ)⌋₊ + 1) t ω

lemma unitClamp_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : unitClamp x = 0 := by
  unfold unitClamp
  have : min x 1 ≤ 0 := (min_le_left _ _).trans hx
  exact max_eq_left this

lemma unitClamp_mem (x : ℝ) : unitClamp x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma wbSum_eq_of_le {N M : ℕ} {t : ℝ} (hNM : N ≤ M) (ht : t ≤ N) (ω : WSpace) :
    wbSum M t ω = wbSum N t ω := by
  unfold wbSum
  rw [← Finset.sum_range_add_sum_Ico _ hNM]
  have : ∑ j ∈ Ico N M, lcB (unitClamp (t - j)) (ω j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [unitClamp_eq_zero_of_nonpos (by linarith), lcB_zero]
  rw [this, add_zero]

lemma wB_eq {t : ℝ≥0} {N : ℕ} (ht : (t : ℝ) ≤ N) (ω : WSpace) : wB t ω = wbSum N t ω := by
  unfold wB
  have h1 : (t : ℝ) ≤ ⌊(t : ℝ)⌋₊ + 1 := (Nat.lt_floor_add_one _).le
  have h1' : (t : ℝ) ≤ ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  rw [← wbSum_eq_of_le (le_max_left (⌊(t : ℝ)⌋₊ + 1) N) h1' ω,
    ← wbSum_eq_of_le (le_max_right (⌊(t : ℝ)⌋₊ + 1) N) ht ω]

lemma wB_zero (ω : WSpace) : wB 0 ω = 0 := by
  rw [wB_eq (N := 1) (by simp)]
  simp [wbSum, unitClamp, lcB_zero]

lemma continuous_wbSum (N : ℕ) (ω : WSpace) : Continuous (fun t : ℝ => wbSum N t ω) := by
  unfold wbSum
  refine continuous_finsetSum _ fun j _ => (continuous_lcB (ω j)).comp ?_
  unfold unitClamp
  fun_prop

lemma continuous_wB (ω : WSpace) : Continuous (fun t : ℝ≥0 => wB t ω) := by
  rw [continuous_iff_continuousAt]
  intro t0
  obtain ⟨N, hN⟩ := exists_nat_gt (t0 : ℝ)
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝 t0, (t : ℝ) < N :=
    NNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hN)
  have hc : ContinuousAt (fun t : ℝ≥0 => wbSum N (t : ℝ) ω) t0 :=
    ((continuous_wbSum N ω).comp NNReal.continuous_coe).continuousAt
  refine hc.congr ?_
  filter_upwards [hev] with t ht
  exact (wB_eq ht.le ω).symm

lemma measurable_wbSum (N : ℕ) (t : ℝ) : Measurable (wbSum N t) := by
  unfold wbSum
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_lcB _).comp (measurable_pi_apply j)

lemma measurable_wB (t : ℝ≥0) : Measurable (wB t) := measurable_wbSum _ _

lemma measurable_wBPath : Measurable (fun (ω : WSpace) (t : ℝ≥0) => wB t ω) :=
  measurable_pi_iff.2 measurable_wB

/-! ### Gaussian laws -/

lemma hasLaw_sum_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Type*} {Y : κ → Ω → ℝ} {v : κ → ℝ≥0} (hm : ∀ j, Measurable (Y j))
    (hind : iIndepFun Y P) (hlaw : ∀ j, HasLaw (Y j) (gaussianReal 0 (v j)) P) (S : Finset κ) :
    HasLaw (fun ω => ∑ j ∈ S, Y j ω) (gaussianReal 0 (∑ j ∈ S, v j)) P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty, gaussianReal_zero_var]
    exact ⟨by fun_prop, by simp⟩
  | insert i s hi ih =>
    have hI : IndepFun (∑ j ∈ s, Y j) (Y i) P :=
      hind.indepFun_finsetSum_of_notMem hm hi
    have hI' : IndepFun (fun ω => ∑ j ∈ s, Y j ω) (Y i) P := by
      convert hI using 1
      ext ω; simp
    have h2 := gaussianReal_add_gaussianReal_of_indepFun hI' ih (hlaw i)
    refine ⟨by have := hm i; fun_prop, ?_⟩
    have e : (fun ω => ∑ j ∈ insert i s, Y j ω) = (fun ω => ∑ j ∈ s, Y j ω) + Y i := by
      ext ω; simp [Finset.sum_insert hi, add_comm]
    rw [e, h2, Finset.sum_insert hi, add_zero, add_comm]

/-- Local quadratic form of a block: `∑∑ a_i a_i' min(clamp(τ_i - j), clamp(τ_i' - j))`. -/
noncomputable def wbVar {ι : Type*} (T : Finset ι) (τ : ι → ℝ≥0) (a : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ T, ∑ i' ∈ T, a i * a i' * min (unitClamp ((τ i : ℝ) - j)) (unitClamp ((τ i' : ℝ) - j))

lemma wbVar_nonneg {ι : Type*} (T : Finset ι) (τ : ι → ℝ≥0) (a : ι → ℝ) (j : ℕ) :
    0 ≤ wbVar T τ a j := by
  have h := tendsto_lcVar T (fun i => unitClamp ((τ i : ℝ) - j)) a (fun i _ => unitClamp_mem _)
  refine ge_of_tendsto' h fun m => ?_
  rw [← sum_lcCoef_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_range_min_unitClamp (N : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxN : x ≤ N) :
    ∑ j ∈ range N, min (unitClamp (x - j)) (unitClamp (y - j)) = min x y := by
  have hmono : ∀ j : ℕ, min (unitClamp (x - j)) (unitClamp (y - j)) = unitClamp (min x y - j) := by
    intro j
    unfold unitClamp
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left]
      have : min (x - j) 1 ≤ min (y - j) 1 := min_le_min_right _ (by linarith)
      exact max_le_max le_rfl this
    · rw [min_eq_right h, min_eq_right]
      have : min (y - j) 1 ≤ min (x - j) 1 := min_le_min_right _ (by linarith)
      exact max_le_max le_rfl this
  simp_rw [hmono]
  rw [sum_unitClamp N (le_min hx hy)]
  exact min_eq_left (min_le_of_left_le hxN)

lemma sum_wbVar {ι : Type*} (T : Finset ι) (τ : ι → ℝ≥0) (a : ι → ℝ) (N : ℕ)
    (hN : ∀ i ∈ T, (τ i : ℝ) ≤ N) :
    ∑ j ∈ range N, wbVar T τ a j = ∑ i ∈ T, ∑ i' ∈ T, a i * a i' * min (τ i : ℝ) (τ i') := by
  unfold wbVar
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' hi' => ?_
  rw [← Finset.mul_sum, sum_range_min_unitClamp N (τ i).coe_nonneg (τ i').coe_nonneg (hN i hi)]

/-- **Finite linear combinations of the glued process are centered Gaussian**, with the Brownian
covariance. -/
theorem hasLaw_wB_comb {ι : Type*} (T : Finset ι) (τ : ι → ℝ≥0) (a : ι → ℝ) :
    HasLaw (fun ω => ∑ i ∈ T, a i * wB (τ i) ω)
      (gaussianReal 0 (∑ i ∈ T, ∑ i' ∈ T, a i * a i' * min (τ i : ℝ) (τ i')).toNNReal)
      wMeasure := by
  classical
  set N : ℕ := T.sup fun i => ⌈(τ i : ℝ)⌉₊ with hNdef
  have hN : ∀ i ∈ T, (τ i : ℝ) ≤ N := fun i hi =>
    (Nat.le_ceil _).trans (by exact_mod_cast Finset.le_sup (f := fun i => ⌈(τ i : ℝ)⌉₊) hi)
  let g : ℕ → LCSpace → ℝ := fun j η => ∑ i ∈ T, a i * lcB (unitClamp ((τ i : ℝ) - j)) η
  have hg : ∀ j, HasLaw (g j) (gaussianReal 0 (wbVar T τ a j).toNNReal) lcMeasure := fun j =>
    hasLaw_lcComb T (fun i => unitClamp ((τ i : ℝ) - j)) a (fun i _ => unitClamp_mem _)
  have hY : ∀ j, HasLaw (fun ω : WSpace => g j (ω j)) (gaussianReal 0 (wbVar T τ a j).toNNReal)
      wMeasure := fun j => (hg j).comp (hasLaw_wCoord j)
  have hgm : ∀ j, Measurable (g j) := fun j =>
    Finset.measurable_sum _ fun i _ => (measurable_lcB _).const_mul _
  have hind : iIndepFun (fun (j : ℕ) (ω : WSpace) => g j (ω j)) wMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ => lcMeasure) (X := g) hgm
  have hsum := hasLaw_sum_indep (P := wMeasure) (fun j => (hgm j).comp (measurable_pi_apply j))
    hind hY (range N)
  have e : (fun ω : WSpace => ∑ i ∈ T, a i * wB (τ i) ω) = fun ω => ∑ j ∈ range N, g j (ω j) := by
    funext ω
    rw [Finset.sum_congr rfl fun i hi => by rw [wB_eq (hN i hi) ω]]
    simp only [wbSum, g, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e]
  have hv : (∑ i ∈ T, ∑ i' ∈ T, a i * a i' * min (τ i : ℝ) (τ i')).toNNReal =
      ∑ j ∈ range N, (wbVar T τ a j).toNNReal := by
    rw [← sum_wbVar T τ a N hN, Real.toNNReal_sum_of_nonneg fun j _ => wbVar_nonneg T τ a j]
  rw [hv]
  exact hsum

lemma hasLaw_wB {t : ℝ≥0} : HasLaw (wB t) (gaussianReal 0 t) wMeasure := by
  have h := hasLaw_wB_comb (Finset.univ : Finset Unit) (fun _ => t) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, min_self, mul_one,
    Real.toNNReal_coe] at h
  exact h

lemma hasGaussianLaw_wB_restrict (I : Finset ℝ≥0) :
    HasGaussianLaw (fun ω => I.restrict (wB · ω)) wMeasure := by
  refine ⟨(measurable_pi_iff.2 fun t => measurable_wB _).aemeasurable, ?_⟩
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  have hL : ∀ ω, L (I.restrict (wB · ω)) =
      ∑ i : I, (L (fun j => if i = j then 1 else 0)) * wB (i : ℝ≥0) ω := by
    intro ω
    have := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) (I.restrict (wB · ω))
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    simp only [Finset.restrict]
  have hlaw := hasLaw_wB_comb (Finset.univ : Finset I) (fun i => (i : ℝ≥0))
    (fun i => L (fun j => if i = j then 1 else 0))
  have hvec : Measurable (fun ω => I.restrict (wB · ω)) :=
    measurable_pi_iff.2 fun t => measurable_wB t.1
  rw [Measure.map_map L.continuous.measurable hvec]
  have : (L ∘ fun ω => I.restrict (wB · ω)) = fun ω =>
      ∑ i : I, (L (fun j => if i = j then 1 else 0)) * wB (i : ℝ≥0) ω := by
    funext ω; exact hL ω
  rw [this]
  exact ⟨0, _, hlaw.map_eq⟩

lemma covariance_wB {s t : ℝ≥0} (hst : s ≤ t) :
    cov[wB s, wB t; wMeasure] = s := by
  have h := hasLaw_wB_comb (Finset.univ : Finset (Fin 2)) ![s, t] (fun _ => 1)
  simp only [Fin.sum_univ_two, one_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    min_self] at h
  have hst' : min (s : ℝ) t = s := min_eq_left (by exact_mod_cast hst)
  rw [min_comm (t : ℝ) s, hst'] at h
  have hv := h.variance_eq
  have e : (fun ω => wB s ω + wB t ω) = wB s + wB t := rfl
  rw [e] at hv
  have m2s := (hasLaw_wB (t := s)).hasGaussianLaw.memLp_two
  have m2t := (hasLaw_wB (t := t)).hasGaussianLaw.memLp_two
  rw [variance_add m2s m2t, (hasLaw_wB (t := s)).variance_eq, (hasLaw_wB (t := t)).variance_eq,
    variance_id_gaussianReal, variance_id_gaussianReal, variance_id_gaussianReal] at hv
  rw [Real.coe_toNNReal _ (by positivity)] at hv
  linarith

/-- The finite-dimensional laws of the glued process are those of Brownian motion. -/
theorem hasLaw_wB_projectiveFamily (I : Finset ℝ≥0) :
    HasLaw (fun ω => I.restrict (wB · ω)) (projectiveFamily I) wMeasure := by
  refine hasLaw_projectiveFamily_of_covariance I measurable_wB (hasGaussianLaw_wB_restrict I)
    (fun t _ => ?_) (fun s _ t _ hst => covariance_wB hst)
  rw [(hasLaw_wB (t := t)).integral_eq, integral_id_gaussianReal]

/-- **The glued Lévy–Ciesielski process is a Brownian motion on `ℝ≥0`**, with every path
continuous and `wB 0 = 0` everywhere. -/
theorem isBrownianReal_wB : IsBrownianReal wB wMeasure where
  hasLaw := hasLaw_wB_projectiveFamily
  cont := Filter.Eventually.of_forall continuous_wB

/-! ### Wiener measure -/

/-- The space of continuous real paths on `ℝ≥0`, with the σ-algebra induced from the product
σ-algebra (equivalently, the Borel σ-algebra of the compact-open topology). -/
abbrev ContPath : Type := {ω : ℝ≥0 → ℝ // Continuous ω}

/-- The path map of the glued process. -/
noncomputable def wPath (ω : WSpace) : ContPath := ⟨fun t => wB t ω, continuous_wB ω⟩

lemma measurable_wPath : Measurable wPath :=
  Measurable.subtype_mk measurable_wBPath

/-- Wiener measure on the space of continuous paths. -/
noncomputable def wienerMeasure : Measure ContPath := wMeasure.map wPath

instance : IsProbabilityMeasure wienerMeasure := by
  unfold wienerMeasure; infer_instance

/-- **Existence of Wiener measure.**  There is a probability measure `μ` on the space of
continuous paths `ℝ≥0 → ℝ` under which the coordinate process is a Brownian motion
(`IsBrownianReal`, whose `cont` field holds for every path) and `ω 0 = 0` almost surely.

The carrier is the subtype `ContPath` of continuous paths and not the full product space
`ℝ≥0 → ℝ`: the set of continuous paths is not measurable for the product σ-algebra (it has
outer measure one under every probability measure with `ω 0 = 0` that is concentrated on it), so
`∀ᵐ ω ∂μ, Continuous ω` would be false on `Measure (ℝ≥0 → ℝ)`. -/
theorem exists_wiener :
    ∃ μ : Measure ContPath, IsProbabilityMeasure μ ∧
      IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) μ ∧ (∀ᵐ ω ∂μ, ω.1 0 = 0) := by
  refine ⟨wienerMeasure, inferInstance, ?_, ?_⟩
  · have hm : Measurable (fun (ω : ContPath) (t : ℝ≥0) => ω.1 t) :=
      measurable_pi_iff.2 fun t => (measurable_pi_apply t).comp measurable_subtype_coe
    refine { hasLaw := fun I => ?_, cont := Filter.Eventually.of_forall fun ω => ω.2 }
    have hr : Measurable (fun (ω : ContPath) => I.restrict (fun t => ω.1 t)) :=
      measurable_pi_iff.2 fun t => hm.eval (a := t.1)
    refine ⟨hr.aemeasurable, ?_⟩
    unfold wienerMeasure
    rw [Measure.map_map hr measurable_wPath]
    exact (hasLaw_wB_projectiveFamily I).map_eq
  · unfold wienerMeasure
    have hms : MeasurableSet {ω : ContPath | ω.1 0 = 0} :=
      measurableSet_eq_fun ((measurable_pi_apply (0 : ℝ≥0)).comp measurable_subtype_coe)
        measurable_const
    rw [ae_map_iff measurable_wPath.aemeasurable hms]
    exact Filter.Eventually.of_forall wB_zero

/-! ### `IsBrownianRealOn` -/

/-- `IsBrownianReal` restricted to the time interval `[0,T]`: the finite-dimensional laws at times `t ≤ T`
are those of Brownian motion and the paths are a.s. continuous on `[0,T]`.  (In the origin project this
is a frozen anchor; here it is a plain definition, copied from
`DirectedUST/Frozen/Brownian/IsBrownianRealOn.lean` @ 49cf5c9.) -/
structure IsBrownianRealOn {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop where
  hasLaw : ∀ I : Finset ℝ≥0, (∀ t ∈ I, t ≤ T) →
    HasLaw (fun ω => I.restrict (B · ω)) (BrownianReal.projectiveFamily I) P
  cont : ∀ᵐ ω ∂P, ContinuousOn (B · ω) {t | t ≤ T}

theorem _root_.ProbabilityTheory.IsBrownianReal.isBrownianRealOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P) (T : ℝ≥0) :
    IsBrownianRealOn T B P where
  hasLaw I _ := h.hasLaw I
  cont := h.cont.mono fun _ hω => hω.continuousOn

end

end BipolarBusemann.Infrastructure.Brownian
