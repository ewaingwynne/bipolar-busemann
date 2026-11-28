module

public import BipolarBusemann.Infrastructure.Brownian.DoobTransform
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Feller continuity and the entrance law of BES(3)

Packet IP2, part B4.  The BES(3) kernel `besKernel s a` is the law of `‖a e₁ + Z‖` for `Z ~ N(0,s)^{⊗3}`
(`besKernel_eq_map`), so weak continuity in `a ∈ [0, ∞)` follows from dominated convergence, with no
analysis of the density:

* `lintegral_besKernel_continuousOn`, `lintegral_besKernel_continuousOn'`: joint continuity of
  `(y, a) ↦ ∫ F(y, z) q_s(a, dz)` on `S × [0, ∞)` for bounded `F` continuous on `S × [0, ∞)`;
* `besKernel_feller`: `a ↦ ∫ f dq_s(a, ·)` is continuous on `[0, ∞)` for `f` bounded continuous;
* `besKernel_zero_eq_map`, `besKernel_zero_apply`: the entrance law `q_s(0, ·)` is the `χ₃` law
  (law of `‖Z‖`, density `(2/s) y² g_s(y)`);
* `iterInt_besKernel_continuousOn`, `iterInt_besKernel_continuousOn_of_continuous`: the iterated kernels
  (the finite-dimensional distributions of `A^x`, `besProcess_fdd`) are continuous in `x ∈ [0, ∞)`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- `besKernel s a` is the law of `‖a e₁ + Z‖` for `Z ~ N(0,s)^{⊗3}` (`a ≥ 0`). -/
theorem besKernel_eq_map (s : ℝ≥0) (hs : s ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    besKernel s a = (Measure.pi fun _ : Fin 3 => gaussianReal 0 s).map
      (fun z : Fin 3 → ℝ => Real.sqrt (∑ j, (axisVec a j + z j) ^ 2)) := by
  ext G hG
  have hm : Measurable fun z : Fin 3 → ℝ => Real.sqrt (∑ j, (axisVec a j + z j) ^ 2) := by
    fun_prop
  rw [Measure.map_apply hm hG]
  have := law_norm_add s hs (axisVec a) hG
  have h2 : Real.sqrt (∑ j : Fin 3, (axisVec a j) ^ 2) = a := by
    rw [Fin.sum_univ_three]; simp [axisVec, Pi.single_apply, Real.sqrt_sq ha]
  rw [h2] at this
  exact this.symm

/-- The sample-path map `ζ ↦ ‖a e₁ + ζ‖`. -/
noncomputable def besNormMap (a : ℝ) (ζ : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ j, (axisVec a j + ζ j) ^ 2)

lemma continuous_axisVec_apply (j : Fin 3) : Continuous fun a : ℝ => axisVec a j := by
  by_cases h : j = 0
  · subst h
    have : (fun a : ℝ => axisVec a 0) = fun a => a := by funext a; simp [axisVec]
    rw [this]; exact continuous_id
  · simpa [axisVec, Pi.single_apply, h] using continuous_const

lemma continuous_besNormMap (ζ : Fin 3 → ℝ) : Continuous fun a : ℝ => besNormMap a ζ := by
  unfold besNormMap
  have := fun j => continuous_axisVec_apply j
  fun_prop

lemma measurable_besNormMap (a : ℝ) : Measurable fun ζ : Fin 3 → ℝ => besNormMap a ζ := by
  unfold besNormMap; fun_prop

/-- **Feller continuity of the BES(3) kernel**, jointly with a parameter. -/
theorem lintegral_besKernel_continuousOn {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] (s : ℝ≥0) (hs : s ≠ 0)
    (S : Set Y) (F : Y → ℝ → ℝ≥0) (C : ℝ≥0) (hC : ∀ y ∈ S, ∀ z, 0 ≤ z → F y z ≤ C)
    (hFm : ∀ y, Measurable (F y))
    (hF : ContinuousOn (fun p : Y × ℝ => F p.1 p.2) (S ×ˢ Set.Ici 0)) :
    ContinuousOn (fun p : Y × ℝ => ∫⁻ z, (F p.1 z : ℝ≥0∞) ∂besKernel s p.2) (S ×ˢ Set.Ici 0) := by
  set ν : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 => gaussianReal 0 s with hν
  haveI : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  set H : Y × ℝ → ℝ := fun p => ∫ ζ, (F p.1 (besNormMap p.2 ζ) : ℝ) ∂ν with hH
  have hHc : ContinuousOn H (S ×ˢ Set.univ) := by
    refine continuousOn_of_dominated (bound := fun _ => (C : ℝ)) ?_ ?_ (integrable_const _) ?_
    · intro p hp
      exact (NNReal.continuous_coe.measurable.comp ((hFm p.1).comp
        (measurable_besNormMap p.2))).aestronglyMeasurable
    · intro p hp
      exact Filter.Eventually.of_forall fun ζ => by
        simp only [Real.norm_eq_abs, NNReal.abs_eq]
        exact_mod_cast hC p.1 hp.1 _ (Real.sqrt_nonneg _)
    · refine Filter.Eventually.of_forall fun ζ => ?_
      have h1 : Continuous fun p : Y × ℝ => (p.1, besNormMap p.2 ζ) :=
        continuous_fst.prodMk ((continuous_besNormMap ζ).comp continuous_snd)
      have h2 : ContinuousOn (fun p : Y × ℝ => F p.1 (besNormMap p.2 ζ)) (S ×ˢ Set.univ) :=
        hF.comp h1.continuousOn (fun p hp => ⟨hp.1, Real.sqrt_nonneg _⟩)
      exact NNReal.continuous_coe.comp_continuousOn h2
  have hrep : ∀ p ∈ S ×ˢ Set.Ici (0 : ℝ), ∫⁻ z, (F p.1 z : ℝ≥0∞) ∂besKernel s p.2 =
      ENNReal.ofReal (H p) := by
    intro p hp
    rw [besKernel_eq_map s hs hp.2]
    have e : (fun z : Fin 3 → ℝ => Real.sqrt (∑ j, (axisVec p.2 j + z j) ^ 2)) = besNormMap p.2 := rfl
    rw [e, lintegral_map (f := fun z => (F p.1 z : ℝ≥0∞))
      (ENNReal.continuous_coe.measurable.comp (hFm p.1)) (measurable_besNormMap p.2)]
    rw [hH]
    simp only
    rw [ofReal_integral_eq_lintegral_ofReal]
    · simp only [ENNReal.ofReal_coe_nnreal]; rfl
    · exact Integrable.of_bound (C := (C : ℝ)) (by
        exact (NNReal.continuous_coe.measurable.comp ((hFm p.1).comp
          (measurable_besNormMap p.2))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ζ => by
          simp only [Real.norm_eq_abs, NNReal.abs_eq]
          exact_mod_cast hC p.1 hp.1 _ (Real.sqrt_nonneg _))
    · exact Filter.Eventually.of_forall fun ζ => NNReal.coe_nonneg _
  refine ContinuousOn.congr (f := fun p : Y × ℝ => ENNReal.ofReal (H p)) ?_ hrep
  exact ENNReal.continuous_ofReal.comp_continuousOn (hHc.mono (Set.prod_mono le_rfl (Set.subset_univ _)))

lemma besKernel_ae_pos (s : ℝ≥0) (a : ℝ) : ∀ᵐ z ∂besKernel s a, 0 < z := by
  rw [ae_iff]
  have := besKernel_compl s a
  convert this using 2
  ext z; simp [not_lt]

/-- Total mass of the BES(3) kernel is `1` for `a ≥ 0`. -/
lemma besKernel_univ (s : ℝ≥0) (hs : s ≠ 0) {a : ℝ} (ha : 0 ≤ a) : besKernel s a Set.univ = 1 := by
  rw [besKernel_eq_map s hs ha, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

/-- The ENNReal-valued form of Feller continuity. -/
theorem lintegral_besKernel_continuousOn' {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (s : ℝ≥0) (hs : s ≠ 0) (S : Set Y) (F : Y → ℝ → ℝ≥0∞) (C : ℝ≥0)
    (hC : ∀ y ∈ S, ∀ z, 0 ≤ z → F y z ≤ C)
    (hFm : ∀ y, Measurable (F y))
    (hF : ContinuousOn (fun p : Y × ℝ => F p.1 p.2) (S ×ˢ Set.Ici 0)) :
    ContinuousOn (fun p : Y × ℝ => ∫⁻ z, F p.1 z ∂besKernel s p.2) (S ×ˢ Set.Ici 0) := by
  have hne : ∀ y ∈ S, ∀ z, 0 ≤ z → F y z ≠ ⊤ := fun y hy z hz =>
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hC y hy z hz)
  have h1 : ContinuousOn (fun p : Y × ℝ => (F p.1 p.2).toNNReal) (S ×ˢ Set.Ici 0) :=
    ENNReal.continuousOn_toNNReal.comp hF (fun p hp => hne p.1 hp.1 p.2 hp.2)
  have h2 := lintegral_besKernel_continuousOn s hs S (fun y z => (F y z).toNNReal) C
    (fun y hy z hz => by
      have := hC y hy z hz
      exact (ENNReal.toNNReal_le_toNNReal (hne y hy z hz) ENNReal.coe_ne_top).2 this |>.trans (by simp))
    (fun y => (ENNReal.measurable_toNNReal.comp (hFm y))) h1
  refine h2.congr fun p hp => ?_
  exact lintegral_congr_ae ((besKernel_ae_pos s p.2).mono fun z hz =>
    (ENNReal.coe_toNNReal (hne p.1 hp.1 z hz.le)).symm)

lemma lag_ne_zero {k : ℕ} {t : Fin (k + 1) → ℝ≥0} (ht : StrictMono t) (ht0 : ∀ i, 0 < t i) :
    t (Fin.last k) - prevTime (fun i : Fin k => t i.castSucc) ≠ 0 := by
  refine (tsub_pos_of_lt ?_).ne'
  by_cases hk : 0 < k
  · have : prevTime (fun i : Fin k => t i.castSucc) = t (⟨k - 1, by omega⟩ : Fin k).castSucc := by
      simp [prevTime, hk]
    rw [this]
    exact ht (Fin.castSucc_lt_last _)
  · have : prevTime (fun i : Fin k => t i.castSucc) = 0 := by simp [prevTime, hk]
    rw [this]; exact ht0 _

lemma exists_bound_nnreal (f : ℝ →ᵇ ℝ≥0) : ∃ C : ℝ≥0, ∀ x, f x ≤ C := by
  obtain ⟨C, hC⟩ := f.bounded
  refine ⟨f 0 + C.toNNReal, fun x => ?_⟩
  have := hC x 0
  rw [NNReal.dist_eq] at this
  have h2 : (f x : ℝ) ≤ f 0 + C := by
    have := (abs_le.1 this).2; linarith
  rw [← NNReal.coe_le_coe]
  push_cast
  exact h2.trans (by simp [Real.coe_toNNReal', le_max_left])

/-- The closed orthant. -/
def orthant (k : ℕ) : Set (Fin k → ℝ) := {y | ∀ i, 0 ≤ y i}

lemma prevPt_continuous_orth {k : ℕ} (hk : 0 < k) (x : ℝ) : Continuous (prevPt (k := k) x) := by
  unfold prevPt; simp only [hk, dif_pos]; exact continuous_apply _

lemma prevPt_nonneg_orth {k : ℕ} (hk : 0 < k) (x : ℝ) {y : Fin k → ℝ} (hy : y ∈ orthant k) :
    0 ≤ prevPt x y := by
  unfold prevPt; simp only [hk, dif_pos]; exact hy _

/-- **Feller continuity of the finite-dimensional distributions of BES(3)** in the starting point
`x ∈ [0,∞)`, for bounded test functions continuous on the orthant. -/
theorem iterInt_besKernel_continuousOn :
    ∀ (k : ℕ) (t : Fin k → ℝ≥0), StrictMono t → (∀ i, 0 < t i) → ∀ (Φ : (Fin k → ℝ) → ℝ≥0∞) (C : ℝ≥0),
      Measurable Φ → (∀ y ∈ orthant k, Φ y ≤ C) → ContinuousOn Φ (orthant k) →
      ContinuousOn (fun x : ℝ => iterInt besKernel x k t Φ) (Set.Ici 0) := by
  intro k
  induction k with
  | zero =>
    intro t _ _ Φ C _ _ _
    simp only [iterInt]
    exact continuousOn_const
  | succ k ih =>
    intro t ht ht0 Φ C hΦ hbd hcont
    have hlag := lag_ne_zero ht ht0
    set lag := t (Fin.last k) - prevTime (fun i : Fin k => t i.castSucc) with hlagdef
    set F : (Fin k → ℝ) → ℝ → ℝ≥0∞ := fun y z => Φ (Fin.snoc (α := fun _ => ℝ) y z) with hF
    have hsnoc : Measurable fun q : (Fin k → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) q.1 q.2 := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact measurable_snd
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
    have hcsnoc : Continuous fun q : (Fin k → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) q.1 q.2 := by
      refine continuous_pi fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact continuous_snd
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
    have hFm : ∀ y, Measurable (F y) := fun y =>
      hΦ.comp (hsnoc.comp (measurable_const.prodMk measurable_id))
    have hmaps : ∀ q ∈ orthant k ×ˢ Set.Ici (0 : ℝ),
        (Fin.snoc (α := fun _ => ℝ) q.1 q.2 : Fin (k + 1) → ℝ) ∈ orthant (k + 1) := by
      intro q hq i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact hq.2
      · simp only [Fin.snoc_castSucc]; exact hq.1 j
    have hFc : ContinuousOn (fun q : (Fin k → ℝ) × ℝ => F q.1 q.2) (orthant k ×ˢ Set.Ici 0) :=
      hcont.comp hcsnoc.continuousOn hmaps
    have hG := lintegral_besKernel_continuousOn' (Y := Fin k → ℝ) lag hlag (orthant k) F C
      (fun y hy z hz => hbd _ (hmaps (y, z) ⟨hy, hz⟩)) hFm hFc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- the case `k = 0`: directly Feller in the starting point
      show ContinuousOn (fun x : ℝ => ∫⁻ z, F (fun i => i.elim0) z ∂besKernel lag (prevPt x (fun i : Fin 0 => (i.elim0 : ℝ)))) _
      have hp : ∀ x : ℝ, prevPt x (fun i : Fin 0 => (i.elim0 : ℝ)) = x := by
        intro x; simp [prevPt]
      simp_rw [hp]
      have := hG.comp (f := fun x : ℝ => ((fun i : Fin 0 => (i.elim0 : ℝ)), x))
        (by fun_prop : Continuous _).continuousOn
        (fun x hx => ⟨fun i => i.elim0, hx⟩)
      exact this
    · -- `k > 0`: induction hypothesis applied to the inner integral
      set Φ' : (Fin k → ℝ) → ℝ≥0∞ := fun y =>
        ∫⁻ z, Φ (Fin.snoc (α := fun _ => ℝ) y z) ∂besKernel lag (prevPt 0 y) with hΦ'
      have hΦ'x : ∀ x y, ∫⁻ z, Φ (Fin.snoc (α := fun _ => ℝ) y z) ∂besKernel lag (prevPt x y) = Φ' y := by
        intro x y
        have hp : prevPt (k := k) x y = prevPt 0 y := by unfold prevPt; simp [hk]
        rw [hp]
      have hΦ'm : Measurable Φ' := measurable_iterInt_step _ 0 hΦ
      have hΦ'b : ∀ y ∈ orthant k, Φ' y ≤ C := by
        intro y hy
        have ha := prevPt_nonneg_orth hk 0 hy
        have hpos := besKernel_ae_pos lag (prevPt 0 y)
        calc Φ' y ≤ ∫⁻ z, (C : ℝ≥0∞) ∂besKernel lag (prevPt 0 y) :=
              lintegral_mono_ae (hpos.mono fun z hz => hbd _ (hmaps (y, z) ⟨hy, hz.le⟩))
          _ = C := by rw [lintegral_const, besKernel_univ lag hlag ha, mul_one]
      have hΦ'c : ContinuousOn Φ' (orthant k) := by
        have := hG.comp (f := fun y : Fin k → ℝ => (y, prevPt 0 y))
          (continuous_id.prodMk (prevPt_continuous_orth hk 0)).continuousOn
          (fun y hy => ⟨hy, prevPt_nonneg_orth hk 0 hy⟩)
        exact this
      have := ih (fun i => t i.castSucc) (fun i j hij => ht (by simpa using hij)) (fun i => ht0 _)
        Φ' C hΦ'm hΦ'b hΦ'c
      refine this.congr fun x _ => ?_
      show iterInt besKernel x k _ (fun y => ∫⁻ z, Φ (Fin.snoc (α := fun _ => ℝ) y z)
        ∂besKernel lag (prevPt x y)) = iterInt besKernel x k _ Φ'
      congr 1
      funext y
      exact hΦ'x x y

/-- **Feller property and entrance law (B4)** for the BES(3) kernel: `a ↦ q_s(a, ·)` is weakly
continuous on `[0, ∞)`, in particular at the entrance point `0`, where `q_s(0, ·)` is the `χ₃` law
(density `(2/s) y² g_s(y)`). -/
theorem besKernel_feller (s : ℝ≥0) (hs : s ≠ 0) (f : ℝ →ᵇ ℝ≥0) :
    ContinuousOn (fun a : ℝ => ∫⁻ z, (f z : ℝ≥0∞) ∂besKernel s a) (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := exists_bound_nnreal f
  have := lintegral_besKernel_continuousOn (Y := Unit) s hs Set.univ (fun _ z => f z) C
    (fun _ _ z _ => hC z) (fun _ => f.continuous.measurable)
    ((f.continuous.comp continuous_snd).continuousOn)
  have h2 := this.comp (f := fun a : ℝ => ((), a)) (by fun_prop : Continuous _).continuousOn
    (fun a ha => ⟨Set.mem_univ _, ha⟩)
  exact h2

/-- The entrance law at `0`: `q_s(0, ·)` is the law of `‖Z‖`, `Z ~ N(0,s)^{⊗3}` (the `χ₃` law). -/
theorem besKernel_zero_eq_map (s : ℝ≥0) (hs : s ≠ 0) :
    besKernel s 0 = (Measure.pi fun _ : Fin 3 => gaussianReal 0 s).map
      (fun z : Fin 3 → ℝ => Real.sqrt (∑ j, z j ^ 2)) := by
  rw [besKernel_eq_map s hs le_rfl]
  congr 2
  funext z
  simp [axisVec]

/-- The `χ₃` density formula at the entrance point. -/
theorem besKernel_zero_apply (s : ℝ≥0) {G : Set ℝ} (hG : MeasurableSet G) :
    besKernel s 0 G = ∫⁻ y in G ∩ Set.Ioi 0, ENNReal.ofReal (2 / s * y ^ 2 * gaussianPDFReal 0 s y) := by
  rw [besKernel_apply s 0 hG]
  simp [besDens]

/-- **B4**: the finite-dimensional distributions of `A^x` are continuous in `x ∈ [0, ∞)`. -/
theorem iterInt_besKernel_continuousOn_of_continuous (k : ℕ) (t : Fin k → ℝ≥0) (ht : StrictMono t)
    (ht0 : ∀ i, 0 < t i) (Φ : (Fin k → ℝ) → ℝ≥0) (hΦ : Continuous Φ) (C : ℝ≥0) (hC : ∀ y, Φ y ≤ C) :
    ContinuousOn (fun x : ℝ => iterInt besKernel x k t (fun y => (Φ y : ℝ≥0∞))) (Set.Ici 0) :=
  iterInt_besKernel_continuousOn k t ht ht0 _ C
    (ENNReal.continuous_coe.measurable.comp hΦ.measurable)
    (fun y _ => by exact_mod_cast hC y)
    (ENNReal.continuous_coe.comp_continuousOn hΦ.continuousOn)

end

end BipolarBusemann.Infrastructure.Brownian
