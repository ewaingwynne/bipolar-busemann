module

public import BipolarBusemann.Internal.Walk.DonskerC
public import BipolarBusemann.Infrastructure.Brownian.WienerPlanar
public import BipolarBusemann.Infrastructure.Brownian.OrthogonalBes
public import BipolarBusemann.Infrastructure.Walk.Cond.BrownianNull
public import BipolarBusemann.Infrastructure.Walk.Cond.PathFunctional

/-!
# The Brownian side of step V3 (packet IP3)

On the product Wiener space `(Wiener4, w4Measure)` the planar path `Z = (B⁰, ρ B⁰ + √(1-ρ²) B¹)` is the
limit of the free Donsker theorem (`tendstoInDistribution_polyDiffusive_planar`).  For the start
parameter `(y, t)` the functionals of `PathFunctional` evaluated on `Z` are the Doob weight of the
Brownian motion `y + B⁰` killed at `0` (`shiftPts_planarPath`, `wgt_planarPath`, `alive_planarPath_iff`),
whose boundary `{min = 0}` is null (`ae_minVal_planar`), and the Doob identity `orthogonal_doob_fdd`
identifies the weighted integral with `y` times the BES(3)-type law (`integral_doob_planar`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology
open BipolarBusemann.Infrastructure.Brownian BipolarBusemann.Infrastructure.Walk.Cond

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

/-- The planar Brownian path `(B⁰, ρ B⁰ + √(1-ρ²) B¹)` as a continuous map `ℝ≥0 → ℝ × ℝ`. -/
def planarPath (ρ : ℝ) (ω : Wiener4) : C(ℝ≥0, ℝ × ℝ) :=
  ⟨fun t ↦ w4Planar ρ t ω, continuous_w4Planar ρ ω⟩

theorem planarPath_apply (ρ : ℝ) (ω : Wiener4) (t : ℝ≥0) :
    planarPath ρ ω t = (w4B 0 t ω, ρ * w4B 0 t ω + Real.sqrt (1 - ρ ^ 2) * w4B 1 t ω) := rfl

theorem measurable_planarPath (ρ : ℝ) : Measurable (planarPath ρ) :=
  ContinuousMap.measurable_iff_eval.2 fun t ↦ measurable_w4Planar ρ t

variable (W : Weights)

/-- **Free Donsker theorem with the planar limit on Wiener space** (IP1c, instantiated). -/
theorem tendstoInDistribution_polyDiffusive_planar :
    TendstoInDistribution (fun (n : ℕ) (ζ : ℕ → Step) ↦ polyDiffusive W n ζ) atTop
      (planarPath W.rho) (fun _ ↦ W.lawN) w4Measure := by
  refine tendstoInDistribution_polyDiffusive W (measurable_planarPath W.rho) ?_ fun t ht k g ↦ ?_
  · exact Filter.Eventually.of_forall fun ω ↦ w4Planar_zero W.rho ω
  · have h := w4Planar_hasLaw W.rho (rho_sq_le_one W) ht k g
    have hs : ∑ j : Fin k, (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) *
        ((g j).1 ^ 2 * 1 + (g j).2 ^ 2 * 1 + 2 * (g j).1 * (g j).2 * W.rho) =
        ∑ j : Fin k, (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) *
          ((g j).1 ^ 2 + 2 * W.rho * (g j).1 * (g j).2 + (g j).2 ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs] at h
    exact h

/-- The same along an arbitrary filter, for a sequence of step counts tending to infinity. -/
theorem tendstoInDistribution_polyDiffusive_planar_comp {ι : Type*} {l : Filter ι} (n : ι → ℕ)
    (hn : Tendsto n l atTop) :
    TendstoInDistribution (fun (i : ι) (ζ : ℕ → Step) ↦ polyDiffusive W (n i) ζ) l
      (planarPath W.rho) (fun _ ↦ W.lawN) w4Measure := by
  have h := tendstoInDistribution_polyDiffusive_planar W
  exact ⟨fun i ↦ h.forall_aemeasurable (n i), h.aemeasurable_limit, h.tendsto.comp hn⟩

/-! ### The functionals on the planar Brownian path -/

/-- The limit parameter `(y, t)`. -/
def limPar {k : ℕ} (y : ℝ) (t : Fin (k + 1) → ℝ≥0) : Par k := (y, fun j ↦ ((t j : ℝ≥0) : ℝ))

/-- The untruncated Doob-weight functional. -/
def Fw {k : ℕ} (G : (Fin (k + 1) → ℝ × ℝ) → ℝ) (φ : ℝ → ℝ) (p : Par k × C(ℝ≥0, ℝ × ℝ)) : ℝ :=
  G (shiftPts p.1 p.2) * (max (wgt p.1 p.2) 0 * φ (minVal p.1 p.2))

/-- The indicator `1{m > 0}`. -/
def indPos (m : ℝ) : ℝ := if 0 < m then 1 else 0

/-- The indicator `1{m ≥ 0}`. -/
def indNonneg (m : ℝ) : ℝ := if 0 ≤ m then 1 else 0

variable {k : ℕ}

theorem shiftPts_planarPath (ρ y : ℝ) (t : Fin (k + 1) → ℝ≥0) (ω : Wiener4) :
    shiftPts (limPar y t) (planarPath ρ ω) = fun j ↦
      (y + w4B 0 (t j) ω, ρ * w4B 0 (t j) ω + Real.sqrt (1 - ρ ^ 2) * w4B 1 (t j) ω) := by
  funext j
  simp only [shiftPts, limPar, pathAt, Real.toNNReal_coe, planarPath_apply]

theorem wgt_planarPath (ρ y : ℝ) (t : Fin (k + 1) → ℝ≥0) (ω : Wiener4) :
    wgt (limPar y t) (planarPath ρ ω) = y + w4B 0 (t (Fin.last k)) ω := by
  simp only [wgt, limPar, pathAt, Real.toNNReal_coe, planarPath_apply]

theorem forall_pathAt_iff (ρ y : ℝ) (t : Fin (k + 1) → ℝ≥0) (ω : Wiener4) (P : ℝ → Prop) :
    (∀ s : ℝ, 0 ≤ s → s ≤ (limPar y t).2 (Fin.last k) → P (y + (pathAt (planarPath ρ ω) s).1)) ↔
      ∀ v : ℝ≥0, v ≤ t (Fin.last k) → P (y + w4B 0 v ω) := by
  constructor
  · intro h v hv
    have := h (v : ℝ) v.2 (by simpa [limPar] using hv)
    simpa [pathAt, Real.toNNReal_coe, planarPath_apply] using this
  · intro h s hs0 hsT
    have hv : s.toNNReal ≤ t (Fin.last k) := by
      rw [Real.toNNReal_le_iff_le_coe]; simpa [limPar] using hsT
    have := h s.toNNReal hv
    simpa [pathAt, planarPath_apply] using this

theorem minVal_pos_planar_iff (ρ y : ℝ) (t : Fin (k + 1) → ℝ≥0) (ω : Wiener4) :
    0 < minVal (limPar y t) (planarPath ρ ω) ↔ ∀ v ≤ t (Fin.last k), 0 < y + w4B 0 v ω := by
  rw [minVal_pos_iff _ _ (by simp [limPar])]
  exact forall_pathAt_iff ρ y t ω (fun r ↦ 0 < r)

theorem minVal_nonneg_planar_iff (ρ y : ℝ) (t : Fin (k + 1) → ℝ≥0) (ω : Wiener4) :
    0 ≤ minVal (limPar y t) (planarPath ρ ω) ↔ ∀ v ≤ t (Fin.last k), 0 ≤ y + w4B 0 v ω := by
  rw [minVal_nonneg_iff _ _ (by simp [limPar])]
  exact forall_pathAt_iff ρ y t ω (fun r ↦ 0 ≤ r)

/-- The boundary `{min = 0}` of the survival event is null on Wiener space. -/
theorem ae_minVal_planar (ρ : ℝ) {y : ℝ} (hy : 0 < y) (t : Fin (k + 1) → ℝ≥0)
    (ht0 : 0 < t (Fin.last k)) :
    ∀ᵐ ω ∂w4Measure, (0 ≤ minVal (limPar y t) (planarPath ρ ω) →
      0 < minVal (limPar y t) (planarPath ρ ω)) := by
  have hnull := null_alive_boundary (P := w4Measure) (B := w4B 0) (isBrownianReal_w4B 0)
    (fun s ↦ (measurable_w4B 0 s).stronglyMeasurable) (continuous_w4B 0)
    (W := fun i : Fin 3 ↦ w4B i.castSucc) (P' := w4Measure)
    (fun i ↦ (isBrownianReal_w4B _).toIsPreBrownianReal)
    (iIndepFun_w4B.precomp (g := Fin.castSucc) (Fin.castSucc_injective 3))
    (fun i s ↦ measurable_w4B _ s) hy (t (Fin.last k)) ht0
  have : ∀ᵐ ω ∂w4Measure, ¬ ((∀ v ≤ t (Fin.last k), 0 ≤ y + w4B 0 v ω) ∧
      ¬ ∀ v ≤ t (Fin.last k), 0 < y + w4B 0 v ω) := by
    have := (compl_mem_ae_iff.2 hnull)
    filter_upwards [this] with ω hω
    simpa [Set.mem_diff] using hω
  filter_upwards [this] with ω hω h
  rw [minVal_pos_planar_iff]
  rw [minVal_nonneg_planar_iff] at h
  by_contra hc
  exact hω ⟨h, hc⟩

theorem measurable_planar_minVal (ρ : ℝ) (θ : Par k) :
    Measurable fun ω : Wiener4 ↦ minVal θ (planarPath ρ ω) :=
  (continuous_minVal.comp (continuous_const.prodMk continuous_id)).measurable.comp
    (measurable_planarPath ρ)

/-- **The Doob identity for the planar path (B3 + B5, real form).**  For `G ≥ 0` continuous and
`y > 0`, `E[G(y + B⁰_{tᵢ}, ρ B⁰_{tᵢ} + c B¹_{tᵢ}) (y + B⁰_{t_last}) 1{y + B⁰ > 0 on [0, t_last]}]` equals
`y · E[G(A^y_{tᵢ}, ρ (A^y_{tᵢ} - y) + c B''_{tᵢ})]`, `A^y` the BES(3) process from `y`. -/
theorem integral_doob_planar {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ j, IsPreBrownianReal (B j) P')
    (hind : iIndepFun (fun j ω t => B j t ω) P') (hm : ∀ j t, Measurable (B j t))
    {y : ℝ} (hy : 0 < y) (ρ : ℝ) (t : Fin (k + 1) → ℝ≥0) (ht : StrictMono t)
    (ht0 : ∀ i, 0 < t i) {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G)
    (hG0 : ∀ z, 0 ≤ G z) :
    ∫ ω, Fw G indPos (limPar y t, planarPath ρ ω) ∂w4Measure =
      y * ∫ ω', G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
        ρ * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' - y) +
          Real.sqrt (1 - ρ ^ 2) * B 3 (t j) ω')) ∂P' := by
  classical
  set c : ℝ := Real.sqrt (1 - ρ ^ 2) with hc
  set Φ : (Fin (k + 1) → ℝ × ℝ) → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal (G (fun j ↦ ((u j).1, (u j).2 - ρ * y))) with hΦ
  have hΦm : Measurable Φ := by
    refine ENNReal.measurable_ofReal.comp (hG.measurable.comp ?_)
    refine measurable_pi_iff.2 fun j ↦ ?_
    exact (((measurable_pi_apply j).comp measurable_id).fst).prodMk
      ((((measurable_pi_apply j).comp measurable_id).snd).sub_const _)
  have hind3 : iIndepFun (fun j ω t => (fun i : Fin 3 ↦ B i.castSucc) j t ω) P' :=
    hind.precomp (g := Fin.castSucc) (Fin.castSucc_injective 3)
  have hind4 : IndepFun (fun ω (j : Fin 3) t => B (Fin.castSucc j) t ω) (fun ω t => B 3 t ω) P' := by
    have h := hind.indepFun_finset (Finset.univ.image (Fin.castSucc : Fin 3 → Fin 4)) {3}
      (by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j
        fin_cases j <;> decide)
      (fun j => (measurable_pi_iff.2 fun t => hm j t))
    have hφ : Measurable fun (p : (i : Finset.univ.image (Fin.castSucc : Fin 3 → Fin 4)) →
        ℝ≥0 → ℝ) => fun (j : Fin 3) =>
          p ⟨Fin.castSucc j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :=
      measurable_pi_iff.2 fun j => measurable_pi_apply _
    have hψ : Measurable fun (p : (i : ({3} : Finset (Fin 4))) → ℝ≥0 → ℝ) =>
        p ⟨3, Finset.mem_singleton_self _⟩ := measurable_pi_apply _
    exact h.comp hφ hψ
  have key := orthogonal_doob_fdd (P := w4Measure) (B := w4B 0) (B' := w4B 1)
    (isBrownianReal_w4B 0) (fun s ↦ (measurable_w4B 0 s).stronglyMeasurable) (continuous_w4B 0)
    (isBrownianReal_w4B 1).toIsPreBrownianReal (fun s ↦ measurable_w4B 1 s)
    (iIndepFun_w4B.indepFun (show (0 : Fin 4) ≠ 1 by decide)) (P' := P')
    (W := fun i : Fin 3 ↦ B i.castSucc) (B'' := B 3) (fun i ↦ hB _) hind3
    (fun i s ↦ hm _ s) (hB 3) (hm 3) hind4 hy ρ c k t ht ht0 Φ hΦm
  -- the survival event
  set S : Set Wiener4 := {ω | (t (Fin.last k) : WithTop ℝ≥0) < hitLE (w4B 0) (-y) 0 ω} with hS
  have hSeq : S = {ω | ∀ v ≤ t (Fin.last k), 0 < y + w4B 0 v ω} := by
    ext ω; exact (alive_iff_tau (continuous_w4B 0) y _ ω).symm
  have hSm : MeasurableSet S := by
    rw [hSeq]; exact measurableSet_alive (fun s ↦ (measurable_w4B 0 s).stronglyMeasurable)
      (continuous_w4B 0) y _
  have hSmem : ∀ ω, ω ∈ S ↔ ∀ v ≤ t (Fin.last k), 0 < y + w4B 0 v ω := fun ω ↦ by
    rw [hSeq]; rfl
  have hpt : ∀ ω, ENNReal.ofReal (Fw G indPos (limPar y t, planarPath ρ ω)) =
      S.indicator (fun ω ↦ Φ (fun i ↦ (y + w4B 0 (t i) ω,
        ρ * (y + w4B 0 (t i) ω) + c * w4B 1 (t i) ω)) *
          ENNReal.ofReal (y + w4B 0 (t (Fin.last k)) ω)) ω := by
    intro ω
    simp only [Fw, shiftPts_planarPath, wgt_planarPath]
    by_cases hω : ω ∈ S
    · have hpos : 0 < minVal (limPar y t) (planarPath ρ ω) :=
        (minVal_pos_planar_iff ρ y t ω).2 ((hSmem ω).1 hω)
      have hw : 0 < y + w4B 0 (t (Fin.last k)) ω := (hSmem ω).1 hω _ le_rfl
      rw [Set.indicator_of_mem hω, indPos, if_pos hpos, mul_one, max_eq_left hw.le,
        ENNReal.ofReal_mul (hG0 _)]
      refine congrArg₂ (· * ·) ?_ rfl
      simp only [hΦ]
      congr 2
      funext j
      refine Prod.ext rfl ?_
      simp only [hc]
      ring
    · have hnpos : ¬ 0 < minVal (limPar y t) (planarPath ρ ω) := fun h ↦
        hω ((hSmem ω).2 ((minVal_pos_planar_iff ρ y t ω).1 h))
      rw [Set.indicator_of_notMem hω, indPos, if_neg hnpos]
      simp
  have hnn : ∀ ω, 0 ≤ Fw G indPos (limPar y t, planarPath ρ ω) := by
    intro ω
    unfold Fw indPos
    refine mul_nonneg (hG0 _) (mul_nonneg (le_max_right _ _) ?_)
    split_ifs <;> norm_num
  have hmeasFw : Measurable fun ω ↦ Fw G indPos (limPar y t, planarPath ρ ω) := by
    unfold Fw
    have h1 : Measurable fun ω ↦ shiftPts (limPar y t) (planarPath ρ ω) :=
      (continuous_shiftPts.comp (continuous_const.prodMk continuous_id)).measurable.comp
        (measurable_planarPath ρ)
    have h2 : Measurable fun ω ↦ wgt (limPar y t) (planarPath ρ ω) :=
      (continuous_wgt.comp (continuous_const.prodMk continuous_id)).measurable.comp
        (measurable_planarPath ρ)
    have h3 := measurable_planar_minVal ρ (limPar y t)
    refine (hG.measurable.comp h1).mul ((h2.max measurable_const).mul ?_)
    exact (Measurable.ite (measurableSet_lt measurable_const h3) measurable_const measurable_const)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hmeasFw.aestronglyMeasurable]
  simp_rw [hpt]
  rw [lintegral_indicator hSm]
  have key' : ∫⁻ ω in S, Φ (fun i ↦ (y + w4B 0 (t i) ω,
        ρ * (y + w4B 0 (t i) ω) + c * w4B 1 (t i) ω)) *
          ENNReal.ofReal (y + w4B 0 (t (Fin.last k)) ω) ∂w4Measure =
      ENNReal.ofReal y * ∫⁻ ω', Φ (fun i ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t i) ω',
        ρ * besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t i) ω' + c * B 3 (t i) ω')) ∂P' := key
  rw [key']
  have hG1 : ∫ ω', G (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω',
        ρ * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' - y) + c * B 3 (t j) ω')) ∂P' =
      (∫⁻ ω', Φ (fun i ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t i) ω',
        ρ * besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t i) ω' + c * B 3 (t i) ω')) ∂P').toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω' ↦ hG0 _)]
    · congr 2
      funext ω'
      simp only [hΦ]
      congr 2
      funext j
      refine Prod.ext rfl ?_
      simp only [hc]
      ring
    · refine (hG.measurable.comp ?_).aestronglyMeasurable
      refine measurable_pi_iff.2 fun j ↦ ?_
      have hA : Measurable fun ω' ↦ besProcess (fun i : Fin 3 ↦ B i.castSucc) y (t j) ω' := by
        show Measurable fun ω' ↦ Real.sqrt (∑ i : Fin 3, (axisVec y i + B i.castSucc (t j) ω') ^ 2)
        exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
          (((hm _ _).const_add _).pow_const 2))
      exact hA.prodMk (((hA.sub_const y).const_mul ρ).add ((hm 3 _).const_mul c))
  rw [hG1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hy.le]

end BipolarBusemann.Internal.Walk
