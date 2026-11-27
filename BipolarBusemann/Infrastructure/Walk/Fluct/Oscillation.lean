/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Recurrence

/-!
# Oscillation of a centred, non-degenerate integer walk (packet LL-B3b, first half)

For a `NondegStepLaw p` (a probability law on `ℤ` with finite second moment, mean zero and not
concentrated at `0`; no skip-free hypothesis) the walk `S_n = ω 0 + ⋯ + ω (n-1)` on `iidLaw p`
is almost surely unbounded above (`ae_exists_walkSum_ge`) and, applying this to the reflected law
`p.map Neg.neg`, unbounded below (`ae_exists_walkSum_le`).

Route: the one-sided proof of `Fluct.Recurrence` (Mathlib CLT + Hewitt-Savage) did not use the
upward skip-free hypothesis except to obtain `σ² > 0`; here `σ² > 0` is derived from `p ≠ δ₀`
(`NondegStepLaw.stepVar_pos`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

/-- A centred, square-integrable law on `ℤ` that is not the Dirac mass at `0`. -/
class NondegStepLaw (p : Measure ℤ) : Prop extends IsProbabilityMeasure p where
  integrable_sq : Integrable (fun a : ℤ => ((a : ℝ)) ^ 2) p
  integral_id : ∫ a : ℤ, (a : ℝ) ∂p = 0
  exists_ne : ∃ a : ℤ, a ≠ 0 ∧ p {a} ≠ 0

variable {p : Measure ℤ}

namespace NondegStepLaw

variable [h : NondegStepLaw p]

theorem stepVar_pos : 0 < stepVar p := by
  unfold stepVar
  rw [integral_pos_iff_support_of_nonneg (fun a => by simp only [Pi.zero_apply]; positivity)
    h.integrable_sq]
  obtain ⟨a, ha, hp⟩ := h.exists_ne
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hp) (measure_mono ?_)
  intro b hb
  rw [Set.mem_singleton_iff] at hb
  subst hb
  simpa [Function.mem_support] using ha

theorem integrable_id : Integrable (fun a : ℤ => (a : ℝ)) p := by
  refine (h.integrable_sq.add (integrable_const (1 : ℝ))).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun a => ?_
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases le_or_gt |(a : ℝ)| 1 with h1 | h1
  · nlinarith [sq_abs (a : ℝ), abs_nonneg (a : ℝ)]
  · nlinarith [sq_abs (a : ℝ)]

end NondegStepLaw

/-- The reflected law of a non-degenerate law is non-degenerate. -/
instance instNondegStepLawNeg [h : NondegStepLaw p] :
    NondegStepLaw (p.map (fun a : ℤ => -a)) where
  measure_univ := by
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
    simp
  integrable_sq := by
    rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable]
    simpa [Function.comp_def] using h.integrable_sq
  integral_id := by
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp [integral_neg, h.integral_id]
  exists_ne := by
    obtain ⟨a, ha, hp⟩ := h.exists_ne
    refine ⟨-a, neg_ne_zero.2 ha, ?_⟩
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have : (fun a : ℤ => -a) ⁻¹' {-a} = {a} := by
      ext b; simp
    rw [this]; exact hp

section CLT

variable [h : NondegStepLaw p]

theorem nd_iIndepFun_coord :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℤ) => (ω i : ℝ)) (iidLaw p) := by
  have := iIndepFun_infinitePi (P := fun _ : ℕ => p) (X := fun _ => (id : ℤ → ℤ))
    (fun _ => measurable_id)
  exact this.comp (fun _ (a : ℤ) => (a : ℝ)) (fun _ => measurable_of_countable _)

theorem nd_identDistrib_coord (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℤ => (ω i : ℝ)) (fun ω : ℕ → ℤ => (ω 0 : ℝ)) (iidLaw p)
      (iidLaw p) := by
  refine ⟨(measurable_of_countable _ |>.comp (measurable_pi_apply i)).aemeasurable,
    (measurable_of_countable _ |>.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  have e : ∀ j : ℕ, (iidLaw p).map (fun ω : ℕ → ℤ => (ω j : ℝ)) =
      p.map (fun a : ℤ => (a : ℝ)) := by
    intro j
    have : (fun ω : ℕ → ℤ => (ω j : ℝ)) = (fun a : ℤ => (a : ℝ)) ∘ (fun ω : ℕ → ℤ => ω j) := rfl
    have hm : (iidLaw p).map (fun f : ℕ → ℤ => f j) = p := Measure.infinitePi_map_eval _ j
    rw [this]
    calc (iidLaw p).map ((fun a : ℤ => (a : ℝ)) ∘ (fun ω : ℕ → ℤ => ω j))
        = ((iidLaw p).map (fun f : ℕ → ℤ => f j)).map (fun a : ℤ => (a : ℝ)) :=
          (Measure.map_map (measurable_of_countable _) (measurable_pi_apply j)).symm
      _ = _ := by rw [hm]
  rw [e i, e 0]

theorem nd_integral_coord_eq (g : ℤ → ℝ) (j : ℕ) :
    ∫ ω, g (ω j) ∂(iidLaw p) = ∫ a, g a ∂p := by
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) j).map_eq
  rw [← integral_map (measurable_pi_apply j).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]
  rw [this]

theorem nd_memLp_coord : MemLp (fun ω : ℕ → ℤ => (ω 0 : ℝ)) 2 (iidLaw p) := by
  have hm : AEStronglyMeasurable (fun ω : ℕ → ℤ => (ω 0 : ℝ)) (iidLaw p) :=
    ((measurable_of_countable (fun a : ℤ => (a : ℝ))).comp
      (measurable_pi_apply 0)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => p) 0).integrable_comp_of_integrable
    (g := fun a : ℤ => (a : ℝ) ^ 2) h.integrable_sq

theorem nd_variance_coord : Var[fun ω : ℕ → ℤ => (ω 0 : ℝ); iidLaw p] = stepVar p := by
  rw [variance_eq_sub nd_memLp_coord]
  have h1 := nd_integral_coord_eq (p := p) (fun a : ℤ => (a : ℝ)) 0
  have h2 := nd_integral_coord_eq (p := p) (fun a : ℤ => (a : ℝ) ^ 2) 0
  simp only [Pi.pow_apply]
  rw [h2, h1, h.integral_id]
  simp [stepVar]

theorem nd_clt_reach : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ M N : ℕ, ∃ n, N ≤ n ∧
    c ≤ iidLaw p {ω | (M : ℤ) ≤ walkSum n ω} := by
  set P := iidLaw p with hP
  have hvar := nd_variance_coord (p := p)
  have hv : Var[fun ω : ℕ → ℤ => (ω 0 : ℝ); P].toNNReal ≠ 0 := by
    rw [hvar]
    intro h0
    have := NondegStepLaw.stepVar_pos (p := p)
    rw [Real.toNNReal_eq_zero] at h0
    linarith
  set v := Var[fun ω : ℕ → ℤ => (ω 0 : ℝ); P].toNNReal with hvdef
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, by simp⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun (i : ℕ) (ω : ℕ → ℤ) => (ω i : ℝ))
    (P := P) hY nd_memLp_coord nd_iIndepFun_coord nd_identDistrib_coord
  have hmean : ∫ ω, (ω 0 : ℝ) ∂P = 0 := by
    have := nd_integral_coord_eq (p := p) (fun a : ℤ => (a : ℝ)) 0
    rw [hP, this, h.integral_id]
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto
    (isOpen_Ioi (a := (1 : ℝ)))
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hlim
  set γ := gaussianReal 0 v with hγ
  have hγ0 : γ (Set.Ioi 1) ≠ 0 := by
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 hv
    have h1 := this h0
    simp at h1
  have hγt : γ (Set.Ioi 1) ≠ ⊤ := measure_ne_top _ _
  have hb : γ (Set.Ioi 1) / 2 < γ (Set.Ioi 1) := ENNReal.half_lt_self hγ0 hγt
  have hev := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hb hlim)
  refine ⟨γ (Set.Ioi 1) / 2, ENNReal.div_pos hγ0 (by norm_num), fun M N => ?_⟩
  obtain ⟨n, hn, hnN⟩ := (hev.and (Filter.eventually_ge_atTop (max N (M ^ 2)))).exists
  refine ⟨n, le_trans (le_max_left _ _) hnN, ?_⟩
  simp only [hmean, mul_zero, sub_zero] at hn
  refine hn.le.trans ?_
  have hmeas : Measurable (fun ω : ℕ → ℤ => (√(n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range n, (ω k : ℝ)) := by
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_of_countable (fun a : ℤ => (a : ℝ))).comp (measurable_pi_apply k)
  rw [Measure.map_apply hmeas measurableSet_Ioi]
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_preimage, Set.mem_Ioi] at hω
  simp only [Set.mem_ofPred_eq]
  have hsum : ∑ k ∈ Finset.range n, (ω k : ℝ) = (walkSum n ω : ℝ) := by
    simp [walkSum]
  rw [hsum] at hω
  have hpos : 0 < √(n : ℝ) := by
    by_contra hc
    have : √(n : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Real.sqrt_nonneg _)
    rw [this] at hω
    simp at hω
    linarith
  have h1 : √(n : ℝ) < (walkSum n ω : ℝ) := by
    rw [← div_eq_inv_mul, lt_div_iff₀ hpos] at hω
    linarith
  have h2 : (M : ℝ) ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : M ^ 2 ≤ n := le_trans (le_max_right _ _) hnN
    exact_mod_cast this
  have h3 : (M : ℝ) < (walkSum n ω : ℝ) := lt_of_le_of_lt h2 h1
  exact_mod_cast h3.le

theorem nd_measure_unboundedEvent_pos : 0 < iidLaw p unboundedEvent := by
  obtain ⟨c, hc, hreach⟩ := nd_clt_reach (p := p)
  have hanti : Antitone fun k : ℕ => reachEvent k k := by
    intro a b hab ω ⟨n, hn, hn2⟩
    exact ⟨n, le_trans hab hn, le_trans (by exact_mod_cast hab) hn2⟩
  rw [unboundedEvent_eq, hanti.measure_iInter
    (fun k => (measurableSet_reachEvent k k).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  refine lt_of_lt_of_le hc (le_iInf fun k => ?_)
  obtain ⟨n, hn, hcn⟩ := hreach k k
  exact hcn.trans (measure_mono fun ω hω => ⟨n, hn, hω⟩)

/-- Hewitt-Savage: a centred non-degenerate walk is unbounded above with probability one. -/
theorem nd_measure_unboundedEvent_eq_one : iidLaw p unboundedEvent = 1 := by
  have hHS := DirectedDistances.Probability.infinitePi_hs_zero_one p unboundedEvent
    measurableSet_unboundedEvent fun σ hσ => unboundedEvent_perm σ hσ
  rcases hHS with h0 | h1
  · exact absurd h0 (nd_measure_unboundedEvent_pos (p := p)).ne'
  · exact h1

/-- A centred non-degenerate walk is almost surely unbounded above. -/
theorem ae_exists_walkSum_ge : ∀ᵐ ω ∂(iidLaw p), ∀ x : ℤ, ∃ n, x ≤ walkSum n ω := by
  have hm := (prob_compl_eq_zero_iff (μ := iidLaw p) measurableSet_unboundedEvent).2
    nd_measure_unboundedEvent_eq_one
  filter_upwards [hm] with ω hω x
  obtain ⟨n, -, hn⟩ := hω x.toNat 0
  exact ⟨n, le_trans (Int.self_le_toNat x) (by exact_mod_cast hn)⟩

end CLT

/-- The reflection of the steps carries `iidLaw p` to `iidLaw (p.map Neg.neg)`. -/
theorem map_negSeq (p : Measure ℤ) [IsProbabilityMeasure p] :
    (iidLaw p).map (fun (ω : ℕ → ℤ) i => -ω i) = iidLaw (p.map (fun a : ℤ => -a)) :=
  Measure.infinitePi_map_pi (μ := fun _ : ℕ => p) (f := fun _ (a : ℤ) => -a)
    (fun _ => measurable_of_countable _)

theorem walkSum_neg (n : ℕ) (ω : ℕ → ℤ) : walkSum n (fun i => -ω i) = -walkSum n ω := by
  simp [walkSum, Finset.sum_neg_distrib]

/-- A centred non-degenerate walk is almost surely unbounded below. -/
theorem ae_exists_walkSum_le [NondegStepLaw p] :
    ∀ᵐ ω ∂(iidLaw p), ∀ x : ℤ, ∃ n, walkSum n ω ≤ x := by
  have h := ae_exists_walkSum_ge (p := p.map (fun a : ℤ => -a))
  rw [← map_negSeq p] at h
  have hmeas : Measurable (fun (ω : ℕ → ℤ) i => -ω i) :=
    measurable_pi_iff.2 fun i => (measurable_of_countable (fun a : ℤ => -a)).comp
      (measurable_pi_apply i)
  filter_upwards [ae_of_ae_map hmeas.aemeasurable h] with ω hω x
  obtain ⟨n, hn⟩ := hω (-x)
  rw [walkSum_neg] at hn
  exact ⟨n, by omega⟩

end BipolarBusemann.Infrastructure.Walk.Fluct
