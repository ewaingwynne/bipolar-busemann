module

public import BipolarBusemann.Infrastructure.Brownian.DoobTransform

/-!
# The boundary of the survival event of Brownian motion is null (packet IP3, deliverable 1)

For a Brownian motion `B` with continuous paths, `y > 0` and `t > 0`,
`P[min_{s ≤ t} (y + B_s) = 0] = 0` (`null_alive_boundary`): the closed survival event
`{∀ s ≤ t, 0 ≤ y + B_s}` and the open one `{∀ s ≤ t, 0 < y + B_s}` differ by a null set.

Proof: with the Doob transform identity `doob_fdd` (time `t`, `G = 1`),
`E[(x + B_t) 1{τ₀(x) > t}] = x` for every `x > 0`.  The closed event is contained in the open event of
start `y + ε` and has larger weight there, so `E[(y + B_t) 1_closed] ≤ y + ε`; hence the weight
`y + B_t` vanishes a.e. on the difference, which is contained a.e. in the null set `{B_t = -y}`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal ENNReal
open BipolarBusemann.Infrastructure.Brownian

namespace BipolarBusemann.Infrastructure.Walk.Cond

@[expose] public section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {W : Fin 3 → ℝ≥0 → Ω' → ℝ}

/-- The Doob weight has mean `x` on the survival event: `E[(x + B_t) 1{τ₀ > t}] = x`. -/
theorem lintegral_alive_weight (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (hW : ∀ i, IsPreBrownianReal (W i) P')
    (hind : iIndepFun (fun i ω t => W i t ω) P') (hmW : ∀ i t, Measurable (W i t))
    {x : ℝ} (hx : 0 < x) (t : ℝ≥0) (ht : 0 < t) :
    ∫⁻ ω in {ω | ∀ v ≤ t, 0 < x + B v ω}, ENNReal.ofReal (x + B t ω) ∂P = ENNReal.ofReal x := by
  have h := doob_fdd hB hm hc hW hind hmW hx 0 (fun _ => t) (fun i j h => by
    exfalso
    have := Fin.lt_def.1 h
    have := i.2
    have := j.2
    omega) (fun _ => ht) (fun _ => 1) measurable_const
  have e : {ω | ∀ v ≤ t, 0 < x + B v ω} = {ω | ((fun _ : Fin 1 => t) (Fin.last 0) : WithTop ℝ≥0) <
      hitLE B (-x) 0 ω} := by
    ext ω; exact alive_iff_tau hc x t ω
  rw [e]
  simpa using h

lemma measurableSet_alive (hm : ∀ t, StronglyMeasurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    (x : ℝ) (t : ℝ≥0) : MeasurableSet {ω | ∀ v ≤ t, 0 < x + B v ω} :=
  (Filtration.natural B hm).le t _ (aliveSet_measurable hm hc x t)

omit [MeasurableSpace Ω] in
lemma closed_eq_iInter_alive (t : ℝ≥0) (y : ℝ) :
    {ω | ∀ v ≤ t, 0 ≤ y + B v ω} =
      ⋂ j : ℕ, {ω | ∀ v ≤ t, 0 < (y + 1 / ((j : ℝ) + 1)) + B v ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro h j v hv
    have := h v hv
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  · intro h v hv
    by_contra hneg
    push Not at hneg
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (neg_pos.2 hneg)
    have := h j v hv
    linarith

lemma measurableSet_closed (hm : ∀ t, StronglyMeasurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    (y : ℝ) (t : ℝ≥0) : MeasurableSet {ω | ∀ v ≤ t, 0 ≤ y + B v ω} := by
  rw [closed_eq_iInter_alive]
  exact MeasurableSet.iInter fun j => measurableSet_alive hm hc _ t

/-- **The boundary of the survival event is null.** -/
theorem null_alive_boundary (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (hW : ∀ i, IsPreBrownianReal (W i) P')
    (hind : iIndepFun (fun i ω t => W i t ω) P') (hmW : ∀ i t, Measurable (W i t))
    {y : ℝ} (hy : 0 < y) (t : ℝ≥0) (ht : 0 < t) :
    P ({ω | ∀ v ≤ t, 0 ≤ y + B v ω} \ {ω | ∀ v ≤ t, 0 < y + B v ω}) = 0 := by
  set C : Set Ω := {ω | ∀ v ≤ t, 0 ≤ y + B v ω} with hC
  set E0 : Set Ω := {ω | ∀ v ≤ t, 0 < y + B v ω} with hE0
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (y + B t ω) with hf
  have hCm : MeasurableSet C := measurableSet_closed hm hc y t
  have hE0m : MeasurableSet E0 := measurableSet_alive hm hc y t
  have hsub : E0 ⊆ C := fun ω h v hv => (h v hv).le
  have hD := lintegral_alive_weight hB hm hc hW hind hmW hy t ht
  have hle : ∫⁻ ω in C, f ω ∂P ≤ ENNReal.ofReal y := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    have hsub' : C ⊆ {ω | ∀ v ≤ t, 0 < (y + ε) + B v ω} := fun ω h v hv => by
      have := h v hv; linarith
    calc ∫⁻ ω in C, f ω ∂P ≤ ∫⁻ ω in {ω | ∀ v ≤ t, 0 < (y + ε) + B v ω}, f ω ∂P :=
          lintegral_mono_set hsub'
      _ ≤ ∫⁻ ω in {ω | ∀ v ≤ t, 0 < (y + ε) + B v ω}, ENNReal.ofReal ((y + ε) + B t ω) ∂P :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (y + ε) :=
          lintegral_alive_weight hB hm hc hW hind hmW (by linarith) t ht
      _ ≤ ENNReal.ofReal y + ε := by
          rw [ENNReal.ofReal_add hy.le hε'.le]; simp
  have hunion : C = E0 ∪ (C \ E0) := (Set.union_sdiff_cancel hsub).symm
  have hdisj : Disjoint E0 (C \ E0) := Set.disjoint_sdiff_right
  have hsum : ∫⁻ ω in C, f ω ∂P = ∫⁻ ω in E0, f ω ∂P + ∫⁻ ω in C \ E0, f ω ∂P := by
    conv_lhs => rw [hunion]
    exact lintegral_union (hCm.diff hE0m) hdisj
  have hzero : ∫⁻ ω in C \ E0, f ω ∂P = 0 := by
    have h1 : ∫⁻ ω in E0, f ω ∂P + ∫⁻ ω in C \ E0, f ω ∂P ≤ ∫⁻ ω in E0, f ω ∂P + 0 := by
      rw [← hsum, add_zero, hD]; exact hle
    have := (ENNReal.add_le_add_iff_left (by rw [hD]; exact ENNReal.ofReal_ne_top)).1 h1
    exact le_antisymm (by simpa using this) bot_le
  have hfm : Measurable f := ((hm t).measurable.const_add y).ennreal_ofReal
  have hae : ∀ᵐ ω ∂P.restrict (C \ E0), f ω = 0 := (lintegral_eq_zero_iff hfm).1 hzero
  rw [ae_restrict_iff' (hCm.diff hE0m)] at hae
  have hnull : P {ω | B t ω = -y} = 0 := by
    have h1 : P {ω | B t ω = -y} = (P.map (B t)) {-y} := by
      rw [Measure.map_apply_of_aemeasurable ((hB.toIsPreBrownianReal.aemeasurable t))
        (measurableSet_singleton _)]
      rfl
    rw [h1, (hB.toIsPreBrownianReal.hasLaw_eval t).map_eq]
    exact gaussianReal_absolutelyContinuous 0 ht.ne' (by simp)
  refine measure_mono_null_ae ?_ hnull
  filter_upwards [hae] with ω hω hmem
  have h1 := hω hmem
  have h2 : y + B t ω ≤ 0 := by simpa [hf, ENNReal.ofReal_eq_zero] using h1
  have h3 : 0 ≤ y + B t ω := hmem.1 t le_rfl
  change B t ω = -y
  linarith

end

end BipolarBusemann.Infrastructure.Walk.Cond
