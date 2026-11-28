/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Probability.ReverseMart

/-!
# Tail-trivial corollaries of downward `L²` convergence

Consequences of `tendsto_eLpNorm_condExp_iInf` for antitone sub-σ-algebras `F k` whose intersection
`⨅ k, F k` is `P`-trivial (every set has measure `0` or `1`):

* `tendsto_eLpNorm_condExp_sub_integral`: `E[f | F k] → E[f]` in `L²`.
* `tendsto_integral_condExp_mul_condExp_mul_indicator`: for bounded `f, g` and events `E k` with
  `P (E k) → 1`, `∫ E[f | F k] * E[g | F k] * 1_{E k} → (∫ f) * (∫ g)` (the corollary used in
  Prop 3.7, step S37.7).
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.ReverseMart

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : ℕ → MeasurableSpace Ω}

/-- If `⨅ F` is `P`-trivial, `E[f | ⨅ F]` is a.e. equal to the constant `E[f]`. -/
theorem condExp_iInf_ae_eq_const (hF : ∀ k, F k ≤ m0)
    (htriv : ∀ s, MeasurableSet[⨅ k, F k] s → P s = 0 ∨ P s = 1) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) :
    condExp (⨅ i, F i) P f =ᵐ[P] fun _ => ∫ x, f x ∂P := by
  have hle := iInf_le_m0 hF
  have hind : Indep m0 (⨅ i, F i) P := by
    rw [Indep_iff]
    intro t1 t2 ht1 ht2
    rcases htriv t2 ht2 with h | h
    · have : P (t1 ∩ t2) = 0 := measure_mono_null Set.inter_subset_right h
      rw [this, h, mul_zero]
    · have hc : P t2ᶜ = 0 := by rw [prob_compl_eq_zero_iff (hle _ ht2)]; exact h
      have : P (t1 ∩ t2) = P t1 := by
        have h1 : P t1 ≤ P (t1 ∩ t2) + P t2ᶜ := by
          calc P t1 = P (t1 ∩ t2 ∪ t1 ∩ t2ᶜ) := by rw [← Set.inter_union_distrib_left]; simp
            _ ≤ _ := (measure_union_le _ _).trans
                (add_le_add le_rfl (measure_mono Set.inter_subset_right))
        rw [hc, add_zero] at h1
        exact le_antisymm (measure_mono Set.inter_subset_left) h1
      rw [this, h, mul_one]
  have h1 := condExp_indep_eq (m₁ := m0) (m₂ := ⨅ i, F i) (μ := P) le_rfl hle
    hf.stronglyMeasurable_mk hind
  have h2 : condExp (⨅ i, F i) P f =ᵐ[P] condExp (⨅ i, F i) P (hf.mk f) :=
    condExp_congr_ae hf.ae_eq_mk
  have h3 : ∫ x, hf.mk f x ∂P = ∫ x, f x ∂P := (integral_congr_ae hf.ae_eq_mk).symm
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx2, hx1, h3]

/-- **Tail-trivial corollary**: if `⨅ k, F k` is `P`-trivial, then `E[f | F k] → E[f]` in `L²`. -/
theorem tendsto_eLpNorm_condExp_sub_integral (hF : ∀ k, F k ≤ m0) (hanti : Antitone F)
    (htriv : ∀ s, MeasurableSet[⨅ k, F k] s → P s = 0 ∨ P s = 1) {f : Ω → ℝ}
    (hf : MemLp f 2 P) :
    Tendsto (fun k => eLpNorm (condExp (F k) P f - fun _ => ∫ x, f x ∂P) 2 P) atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_condExp_iInf hF hanti hf
  have hc := condExp_iInf_ae_eq_const hF htriv hf.aestronglyMeasurable
  refine h.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [hc] with x hx
  simp only [Pi.sub_apply, hx]

/-- `L¹` convergence of `E[f | F k]` to `E[f]` in the tail-trivial case. -/
theorem tendsto_integral_abs_condExp_sub (hF : ∀ k, F k ≤ m0) (hanti : Antitone F)
    (htriv : ∀ s, MeasurableSet[⨅ k, F k] s → P s = 0 ∨ P s = 1) {f : Ω → ℝ}
    (hf : MemLp f 2 P) :
    Tendsto (fun k => ∫ x, |condExp (F k) P f x - ∫ y, f y ∂P| ∂P) atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_condExp_sub_integral hF hanti htriv hf
  have h2 : Tendsto (fun k => (eLpNorm (condExp (F k) P f - fun _ => ∫ x, f x ∂P) 2 P).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine squeeze_zero (fun k => integral_nonneg fun x => abs_nonneg _) (fun k => ?_) h2
  have hmem : MemLp (condExp (F k) P f - fun _ => ∫ x, f x ∂P) 2 P :=
    (MemLp.condExp (m := F k) (by norm_num) hf).sub (memLp_const _)
  have hint : ∫ x, |condExp (F k) P f x - ∫ y, f y ∂P| ∂P =
      (eLpNorm (condExp (F k) P f - fun _ => ∫ x, f x ∂P) 1 P).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm hmem.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm hmem.aestronglyMeasurable]
    simp [Real.norm_eq_abs]
  rw [hint]
  exact ENNReal.toReal_mono hmem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

/-- Quantitative bound behind the product corollary: for `f, g` bounded by `C` and an event `E`,
`|∫ E[f|F k] E[g|F k] 1_E - E f E g| ≤ C ‖E[f|F k] - E f‖₁ + |E f| ‖E[g|F k] - E g‖₁
+ |E f E g| P(Eᶜ)`. -/
theorem abs_integral_condExp_mul_indicator_sub_le (hm : ∀ k, F k ≤ m0) (k : ℕ)
    {f g : Ω → ℝ} {C : NNReal}
    (hfC : ∀ᵐ x ∂P, |f x| ≤ C) (hgC : ∀ᵐ x ∂P, |g x| ≤ C) {E : Set Ω} (hE : MeasurableSet E) :
    |∫ x, condExp (F k) P f x * condExp (F k) P g x * E.indicator (fun _ => (1 : ℝ)) x ∂P
        - (∫ x, f x ∂P) * ∫ x, g x ∂P|
      ≤ C * ∫ x, |condExp (F k) P f x - ∫ y, f y ∂P| ∂P
        + |∫ x, f x ∂P| * ∫ x, |condExp (F k) P g x - ∫ y, g y ∂P| ∂P
        + |(∫ x, f x ∂P) * ∫ x, g x ∂P| * (P Eᶜ).toReal := by
  set c := ∫ x, f x ∂P with hc
  set d := ∫ x, g x ∂P with hd
  set a := condExp (F k) P f with ha
  set b := condExp (F k) P g with hb
  have haC : ∀ᵐ x ∂P, |a x| ≤ C := ae_bdd_abs_condExp_of_ae_bdd_abs (m := F k) hfC
  have hbC : ∀ᵐ x ∂P, |b x| ≤ C := ae_bdd_abs_condExp_of_ae_bdd_abs (m := F k) hgC
  have hai : Integrable a P := integrable_condExp
  have hbi : Integrable b P := integrable_condExp
  have ham : AEStronglyMeasurable a P :=
    ((stronglyMeasurable_condExp (m := F k) (μ := P) (f := f)).mono (hm k)).aestronglyMeasurable
  have hbm : AEStronglyMeasurable b P :=
    ((stronglyMeasurable_condExp (m := F k) (μ := P) (f := g)).mono (hm k)).aestronglyMeasurable
  have hind : AEStronglyMeasurable (E.indicator (fun _ => (1 : ℝ))) P :=
    (measurable_const.indicator hE).aestronglyMeasurable
  have hSi : Integrable (fun x => a x * b x * E.indicator (fun _ => (1 : ℝ)) x) P := by
    refine Integrable.of_bound (C := (C : ℝ) * C) ((ham.mul hbm).mul hind) ?_
    filter_upwards [haC, hbC] with x h1 h2
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, mul_one, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    · simp only [Set.indicator_of_notMem hx, mul_zero, norm_zero]; positivity
  have h1i : Integrable (fun x => |a x - c|) P := (hai.sub (integrable_const c)).abs
  have h2i : Integrable (fun x => |b x - d|) P := (hbi.sub (integrable_const d)).abs
  have hEc : Integrable (Eᶜ.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hE.compl
  have hint_eq : ∫ x, (a x * b x * E.indicator (fun _ => (1 : ℝ)) x - c * d) ∂P =
      (∫ x, a x * b x * E.indicator (fun _ => (1 : ℝ)) x ∂P) - c * d := by
    rw [integral_sub hSi (integrable_const _)]; simp
  have hH : ∫ x, (C * |a x - c| + |c| * |b x - d| + |c * d| * Eᶜ.indicator (fun _ => (1 : ℝ)) x) ∂P
      = C * ∫ x, |a x - c| ∂P + |c| * ∫ x, |b x - d| ∂P + |c * d| * (P Eᶜ).toReal := by
    rw [integral_add (f := fun x => (C : ℝ) * |a x - c| + |c| * |b x - d|)
        (g := fun x => |c * d| * Eᶜ.indicator (fun _ => (1 : ℝ)) x)
        ((h1i.const_mul _).add (h2i.const_mul _)) (hEc.const_mul _),
      integral_add (f := fun x => (C : ℝ) * |a x - c|) (g := fun x => |c| * |b x - d|)
        (h1i.const_mul _) (h2i.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_indicator_const _ hE.compl]
    simp [Measure.real]
  rw [← hint_eq, ← hH]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le ?_ ?_)
  · exact ((h1i.const_mul _).add (h2i.const_mul _)).add (hEc.const_mul _)
  · filter_upwards [haC, hbC] with x h1 h2
    have hC0 : (0 : ℝ) ≤ C := C.2
    have e1 : 0 ≤ |c| * |b x - d| := by positivity
    have e2 : 0 ≤ (C : ℝ) * |a x - c| := by positivity
    by_cases hx : x ∈ E
    · have hxc : x ∉ Eᶜ := fun h => h hx
      simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hxc, mul_one, mul_zero,
        add_zero, Real.norm_eq_abs]
      have : a x * b x - c * d = (a x - c) * b x + c * (b x - d) := by ring
      rw [this]
      calc |(a x - c) * b x + c * (b x - d)| ≤ |(a x - c) * b x| + |c * (b x - d)| :=
            abs_add_le _ _
        _ ≤ C * |a x - c| + |c| * |b x - d| := by
            rw [abs_mul, abs_mul]
            have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (a x - c))
            linarith
    · have hxc : x ∈ Eᶜ := hx
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hxc, mul_one, mul_zero,
        zero_sub, abs_neg, Real.norm_eq_abs]
      linarith

/-- **Product corollary (S37.7)**: for bounded `f, g`, a `P`-trivial `⨅ F` and events `E k` with
`P (E k) → 1`, `∫ E[f|F k] E[g|F k] 1_{E k} → (∫ f) (∫ g)`. -/
theorem tendsto_integral_condExp_mul_condExp_mul_indicator (hF : ∀ k, F k ≤ m0)
    (hanti : Antitone F) (htriv : ∀ s, MeasurableSet[⨅ k, F k] s → P s = 0 ∨ P s = 1)
    {f g : Ω → ℝ} {C : NNReal} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hfC : ∀ᵐ x ∂P, |f x| ≤ C) (hgC : ∀ᵐ x ∂P, |g x| ≤ C)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (hPE : Tendsto (fun k => P (E k)) atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x, condExp (F k) P f x * condExp (F k) P g x *
        (E k).indicator (fun _ => (1 : ℝ)) x ∂P) atTop
      (𝓝 ((∫ x, f x ∂P) * ∫ x, g x ∂P)) := by
  have hf2 : MemLp f 2 P := MemLp.of_bound hf C (by simpa [Real.norm_eq_abs] using hfC)
  have hg2 : MemLp g 2 P := MemLp.of_bound hg C (by simpa [Real.norm_eq_abs] using hgC)
  have t1 := tendsto_integral_abs_condExp_sub hF hanti htriv hf2
  have t2 := tendsto_integral_abs_condExp_sub hF hanti htriv hg2
  have t3 : Tendsto (fun k => (P (E k)ᶜ).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (P (E k)).toReal) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hPE
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simp only [sub_self] at h2
    refine h2.congr fun k => ?_
    have := probReal_compl_eq_one_sub (μ := P) (hE k)
    simpa [Measure.real] using this.symm
  have hbd : Tendsto (fun k => (C : ℝ) * ∫ x, |condExp (F k) P f x - ∫ y, f y ∂P| ∂P
        + |∫ x, f x ∂P| * ∫ x, |condExp (F k) P g x - ∫ y, g y ∂P| ∂P
        + |(∫ x, f x ∂P) * ∫ x, g x ∂P| * (P (E k)ᶜ).toReal) atTop (𝓝 0) := by
    have := ((t1.const_mul (C : ℝ)).add (t2.const_mul |∫ x, f x ∂P|)).add
      (t3.const_mul |(∫ x, f x ∂P) * ∫ x, g x ∂P|)
    simpa using this
  have key : Tendsto (fun k => (∫ x, condExp (F k) P f x * condExp (F k) P g x *
        (E k).indicator (fun _ => (1 : ℝ)) x ∂P) - (∫ x, f x ∂P) * ∫ x, g x ∂P) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) hbd
    rw [Real.norm_eq_abs]
    exact abs_integral_condExp_mul_indicator_sub_le hF k hfC hgC (hE k)
  simpa using key.add_const ((∫ x, f x ∂P) * ∫ x, g x ∂P)

end BipolarBusemann.Infrastructure.ReverseMart
