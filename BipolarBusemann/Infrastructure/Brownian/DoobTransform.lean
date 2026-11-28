module

public import BipolarBusemann.Infrastructure.Brownian.BesFdd
public import BipolarBusemann.Infrastructure.Brownian.KilledBM

/-!
# The Doob transform of killed Brownian motion is BES(3), finite-dimensional form

Packet IP2, part B3.

* `besKernel_mul_lintegral`: `a · q_s(a, dz) = z · p⁰_s(a, dz)` (the `h`-transform with `h(z) = z`);
* `iterInt_bes_eq_killed`: the same identity for the iterated kernels,
  `x · iterInt q = iterInt p⁰ (· × last coordinate)`;
* `doob_fdd`: for a Brownian motion `B`, a Brownian triple `W`, `x > 0`, `0 < t₀ < ⋯ < t_k` and `G ≥ 0`,
  `E[G(x + B_{t₀}, …, x + B_{t_k}) (x + B_{t_k}) 1{τ₀ > t_k}] = x · E[G(A^x_{t₀}, …, A^x_{t_k})]`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

lemma killedDens_nonpos (s : ℝ≥0) {a y : ℝ} (ha : a ≤ 0) (hy : 0 ≤ y) : killedDens s a y ≤ 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [killedDens, gaussianPDFReal_def]
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0)
  unfold killedDens
  simp only [gaussianPDFReal_def, sub_zero, sub_nonpos]
  have hc : 0 < (√(2 * Real.pi * (s : ℝ)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
  rw [div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- **The Doob transform at the kernel level**: `a · q_s(a, dz) = z · p⁰_s(a, dz)`. -/
lemma besKernel_mul_lintegral (s : ℝ≥0) (a : ℝ) {Ψ : ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ENNReal.ofReal a * ∫⁻ z, Ψ z ∂besKernel s a =
      ∫⁻ z, Ψ z * ENNReal.ofReal z ∂killedKernel s a := by
  unfold besKernel killedKernel
  rw [Kernel.withDensity_apply _ (measurable_besDens s), Kernel.withDensity_apply _ (measurable_killedDens s),
    Kernel.const_apply,
    lintegral_withDensity_eq_lintegral_mul₀ (by exact (ENNReal.measurable_ofReal.comp (measurable_besDens_real s a)).aemeasurable) hΨ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun z => Ψ z * ENNReal.ofReal z)
      (by exact (ENNReal.measurable_ofReal.comp
        (by simp only [killedDens, gaussianPDFReal_def]; fun_prop : Measurable fun y => killedDens s a y)).aemeasurable)
      (hΨ.mul ENNReal.measurable_ofReal).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := hy
  simp only [Pi.mul_apply]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [ENNReal.ofReal_of_nonpos ha.le, ENNReal.ofReal_of_nonpos (killedDens_nonpos s ha.le hy0.le)]
    simp
  · simp [killedDens_zero_left]
  · have hkd := killedDens_nonneg s ha.le hy0.le
    have : ENNReal.ofReal a * ENNReal.ofReal (besDens s a y) = ENNReal.ofReal y * ENNReal.ofReal (killedDens s a y) := by
      rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hy0.le]
      congr 1
      simp only [besDens, ha.ne', if_false]
      field_simp
    calc ENNReal.ofReal a * (ENNReal.ofReal (besDens s a y) * Ψ y)
        = (ENNReal.ofReal a * ENNReal.ofReal (besDens s a y)) * Ψ y := by ring
      _ = _ := by rw [this]; ring

lemma prevPt_snoc {k : ℕ} (x : ℝ) (y : Fin k → ℝ) (z : ℝ) :
    prevPt x (Fin.snoc (α := fun _ => ℝ) y z : Fin (k + 1) → ℝ) = z := by
  unfold prevPt
  simp only [Nat.succ_pos, dif_pos]
  have : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
    ext; simp
  rw [this, Fin.snoc_last]

lemma measurable_iterInt_step {k : ℕ} (K : Kernel ℝ ℝ) [IsSFiniteKernel K] (x : ℝ)
    {Φ : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun y : Fin k → ℝ => ∫⁻ z, Φ (Fin.snoc (α := fun _ => ℝ) y z) ∂K (prevPt x y) := by
  have hf : Measurable fun q : (Fin k → ℝ) × ℝ => Φ (Fin.snoc (α := fun _ => ℝ) q.1 q.2) := by
    refine hΦ.comp ?_
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact measurable_snd
    · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
  have := Measurable.lintegral_kernel_prod_right (κ := K.comap (prevPt x) (measurable_prevPt x))
    (f := fun (y : Fin k → ℝ) z => Φ (Fin.snoc (α := fun _ => ℝ) y z)) (by fun_prop)
  simpa using this

/-- **Doob transform for the iterated kernels.** -/
theorem iterInt_bes_eq_killed (x : ℝ) :
    ∀ (k : ℕ) (t : Fin k → ℝ≥0) (Φ : (Fin k → ℝ) → ℝ≥0∞), Measurable Φ →
      ENNReal.ofReal x * iterInt besKernel x k t Φ =
        iterInt killedKernel x k t (fun y => Φ y * ENNReal.ofReal (prevPt x y)) := by
  intro k
  induction k with
  | zero =>
    intro t Φ hΦ
    simp only [iterInt, prevPt, Nat.lt_irrefl, dif_neg, not_false_eq_true]
    ring
  | succ k ih =>
    intro t Φ hΦ
    set Φ' : (Fin k → ℝ) → ℝ≥0∞ := fun y =>
      ∫⁻ z, Φ (Fin.snoc (α := fun _ => ℝ) y z)
        ∂besKernel (t (Fin.last k) - prevTime (fun i : Fin k => t i.castSucc)) (prevPt x y) with hΦ'
    have hΦ'm : Measurable Φ' := measurable_iterInt_step _ x hΦ
    show ENNReal.ofReal x * iterInt besKernel x k (fun i => t i.castSucc) Φ' = _
    rw [ih _ Φ' hΦ'm]
    show iterInt killedKernel x k _ _ = iterInt killedKernel x k _ _
    congr 1
    funext y
    rw [hΦ']
    simp only []
    have hmeas : Measurable fun z => Φ (Fin.snoc (α := fun _ => ℝ) y z) := by
      refine hΦ.comp ?_
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact measurable_id
      · simp only [Fin.snoc_castSucc]; exact measurable_const
    have := besKernel_mul_lintegral (t (Fin.last k) - prevTime (fun i : Fin k => t i.castSucc))
      (prevPt x y) hmeas
    rw [mul_comm, this]
    simp only [prevPt_snoc]

lemma prevPt_succ {k : ℕ} (x : ℝ) (y : Fin (k + 1) → ℝ) : prevPt x y = y (Fin.last k) := by
  unfold prevPt
  simp only [Nat.succ_pos, dif_pos]
  rfl

/-- **B3: the Doob transform identity, finite-dimensional form.**  Let `B` be a Brownian motion (on
`Ω`) and `W` a Brownian triple (on `Ω'`), `x > 0`, `0 < t₀ < ⋯ < t_k` and `G ≥ 0` measurable.  With
`τ₀ = hitLE B (-x) 0` the first time `x + B ≤ 0`:
`E[G(x + B_{t₀}, …, x + B_{t_k}) · (x + B_{t_k}) · 1{τ₀ > t_k}] = x · E[G(A^x_{t₀}, …, A^x_{t_k})]`
where `A^x = ‖x e₁ + W‖` is BES(3) started at `x`. -/
theorem doob_fdd {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Fin 3 → ℝ≥0 → Ω' → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) P')
    (hind : iIndepFun (fun i ω t => W i t ω) P') (hmW : ∀ i t, Measurable (W i t))
    {x : ℝ} (hx : 0 < x) (k : ℕ) (t : Fin (k + 1) → ℝ≥0) (ht : StrictMono t)
    (ht0 : ∀ i, 0 < t i) (G : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω in {ω | (t (Fin.last k) : WithTop ℝ≥0) < hitLE B (-x) 0 ω},
        G (fun i => x + B (t i) ω) * ENNReal.ofReal (x + B (t (Fin.last k)) ω) ∂P =
      ENNReal.ofReal x * ∫⁻ ω', G (fun i => besProcess W x (t i) ω') ∂P' := by
  have hΦ : Measurable fun y : Fin (k + 1) → ℝ => G y * ENNReal.ofReal (y (Fin.last k)) :=
    hG.mul (ENNReal.measurable_ofReal.comp (measurable_pi_apply _))
  have h1 := killed_fdd hB hm hc hx k t ht ht0 _ hΦ
  have h2 := iterInt_bes_eq_killed x (k + 1) t G hG
  have h3 := besProcess_fdd hW hind hmW hx.le (k + 1) t ht ht0 G hG
  simp only [prevPt_succ] at h2
  simp only at h1
  rw [h1, ← h2, h3]

end

end BipolarBusemann.Infrastructure.Brownian
