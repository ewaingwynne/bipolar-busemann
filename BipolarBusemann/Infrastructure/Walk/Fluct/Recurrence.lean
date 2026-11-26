/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Wald
public import DirectedDistances.Probability.IIDHewittSavage
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Recurrence upward (FL5, design F2)

For a `SkipFreeStepLaw p`, `P[∃ n, S_n ≥ 1] = 1` (`measure_exists_walkSum_ge_one`).

Route (not the design's strong-Markov route): Mathlib's CLT
(`tendstoInDistribution_inv_sqrt_mul_sum_sub`) and the portmanteau inequality for the open set
`(1, ∞)` give `c > 0` with `P[S_n ≥ M] ≥ c` for arbitrarily large `n`, for every `M`; hence
`P[limsup S_n = ∞] ≥ c > 0` by continuity from above; this event is invariant under finite
permutations of the steps, so the Hewitt-Savage 0-1 law (`DirectedDistances.Probability.
infinitePi_hs_zero_one`) gives probability `1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

variable {p : Measure ℤ}

/-- `{limsup S_n = ∞}`. -/
def unboundedEvent : Set (ℕ → ℤ) := {ω | ∀ M N : ℕ, ∃ n, N ≤ n ∧ (M : ℤ) ≤ walkSum n ω}

/-- `{∃ n ≥ N, S_n ≥ M}`. -/
def reachEvent (M N : ℕ) : Set (ℕ → ℤ) := {ω | ∃ n, N ≤ n ∧ (M : ℤ) ≤ walkSum n ω}

theorem measurable_walkSum (n : ℕ) : Measurable (walkSum n) := by
  unfold walkSum
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

theorem measurableSet_reachEvent (M N : ℕ) : MeasurableSet (reachEvent M N) := by
  have : reachEvent M N = ⋃ n : ℕ, ⋃ _ : N ≤ n, {ω | (M : ℤ) ≤ walkSum n ω} := by
    ext ω; simp [reachEvent]
  rw [this]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (measurable_walkSum n)

theorem unboundedEvent_eq : unboundedEvent = ⋂ k : ℕ, reachEvent k k := by
  ext ω
  simp only [unboundedEvent, reachEvent, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h k; exact h k k
  · intro h M N
    obtain ⟨n, hn, hn2⟩ := h (max M N)
    exact ⟨n, le_trans (le_max_right _ _) hn, le_trans (by exact_mod_cast le_max_left M N) hn2⟩

theorem measurableSet_unboundedEvent : MeasurableSet unboundedEvent := by
  rw [unboundedEvent_eq]
  exact MeasurableSet.iInter fun k => measurableSet_reachEvent k k

theorem walkSum_perm_eq (σ : Equiv.Perm ℕ) (hσ : {i | σ i ≠ i}.Finite) :
    ∃ N, ∀ n, N ≤ n → ∀ ω : ℕ → ℤ, walkSum n (fun i => ω (σ i)) = walkSum n ω := by
  obtain ⟨N, hN⟩ := hσ.bddAbove
  refine ⟨N + 1, fun n hn ω => ?_⟩
  unfold walkSum
  refine Finset.sum_equiv σ (fun i => ?_) (fun i _ => rfl)
  simp only [Finset.mem_range]
  by_cases hi : σ i = i
  · rw [hi]
  · have h1 : i ≤ N := hN hi
    have h2 : σ i ≤ N := hN (by
      intro h; exact hi (σ.injective h))
    omega

theorem unboundedEvent_perm (σ : Equiv.Perm ℕ) (hσ : {i | σ i ≠ i}.Finite) :
    (fun (x : ℕ → ℤ) (i : ℕ) => x (σ i)) ⁻¹' unboundedEvent = unboundedEvent := by
  obtain ⟨N0, hN⟩ := walkSum_perm_eq σ hσ
  ext ω
  simp only [Set.mem_preimage, unboundedEvent, Set.mem_ofPred_eq]
  constructor
  · intro h M N
    obtain ⟨n, hn, hn2⟩ := h M (max N N0)
    refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
    rwa [hN n (le_trans (le_max_right _ _) hn)] at hn2
  · intro h M N
    obtain ⟨n, hn, hn2⟩ := h M (max N N0)
    refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
    rwa [hN n (le_trans (le_max_right _ _) hn)]

end BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Infrastructure.Walk

variable {p : Measure ℤ}

section CLT

variable [h : SkipFreeStepLaw p]

theorem iIndepFun_coord : iIndepFun (fun (i : ℕ) (ω : ℕ → ℤ) => (ω i : ℝ)) (iidLaw p) := by
  have := iIndepFun_infinitePi (P := fun _ : ℕ => p) (X := fun _ => (id : ℤ → ℤ))
    (fun _ => measurable_id)
  exact this.comp (fun _ (a : ℤ) => (a : ℝ)) (fun _ => measurable_of_countable _)

theorem identDistrib_coord (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℤ => (ω i : ℝ)) (fun ω : ℕ → ℤ => (ω 0 : ℝ)) (iidLaw p) (iidLaw p) := by
  refine ⟨(measurable_of_countable _ |>.comp (measurable_pi_apply i)).aemeasurable,
    (measurable_of_countable _ |>.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  have e : ∀ j : ℕ, (iidLaw p).map (fun ω : ℕ → ℤ => (ω j : ℝ)) = p.map (fun a : ℤ => (a : ℝ)) := by
    intro j
    have : (fun ω : ℕ → ℤ => (ω j : ℝ)) = (fun a : ℤ => (a : ℝ)) ∘ (fun ω : ℕ → ℤ => ω j) := rfl
    have hm : (iidLaw p).map (fun f : ℕ → ℤ => f j) = p := Measure.infinitePi_map_eval _ j
    rw [this]
    calc (iidLaw p).map ((fun a : ℤ => (a : ℝ)) ∘ (fun ω : ℕ → ℤ => ω j))
        = ((iidLaw p).map (fun f : ℕ → ℤ => f j)).map (fun a : ℤ => (a : ℝ)) :=
          (Measure.map_map (measurable_of_countable _) (measurable_pi_apply j)).symm
      _ = _ := by rw [hm]
  rw [e i, e 0]

theorem integral_coord_eq (g : ℤ → ℝ) (j : ℕ) :
    ∫ ω, g (ω j) ∂(iidLaw p) = ∫ a, g a ∂p := by
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) j).map_eq
  rw [← integral_map (measurable_pi_apply j).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]
  rw [this]

theorem memLp_coord : MemLp (fun ω : ℕ → ℤ => (ω 0 : ℝ)) 2 (iidLaw p) := by
  have hm : AEStronglyMeasurable (fun ω : ℕ → ℤ => (ω 0 : ℝ)) (iidLaw p) :=
    ((measurable_of_countable (fun a : ℤ => (a : ℝ))).comp
      (measurable_pi_apply 0)).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hm).2 (integrable_coord_sq 0)

theorem variance_coord : Var[fun ω : ℕ → ℤ => (ω 0 : ℝ); iidLaw p] = stepVar p := by
  rw [variance_eq_sub memLp_coord]
  have h1 := integral_coord_eq (p := p) (fun a : ℤ => (a : ℝ)) 0
  have h2 := integral_coord_eq (p := p) (fun a : ℤ => (a : ℝ) ^ 2) 0
  simp only [Pi.pow_apply] 
  rw [h2, h1, h.integral_id]
  simp [stepVar]

theorem clt_reach : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ M N : ℕ, ∃ n, N ≤ n ∧
    c ≤ iidLaw p {ω | (M : ℤ) ≤ walkSum n ω} := by
  set P := iidLaw p with hP
  have hvar := variance_coord (p := p)
  have hv : Var[fun ω : ℕ → ℤ => (ω 0 : ℝ); P].toNNReal ≠ 0 := by
    rw [hvar]
    intro h0
    have := SkipFreeStepLaw.stepVar_pos (p := p)
    rw [Real.toNNReal_eq_zero] at h0
    linarith
  set v := Var[fun ω : ℕ → ℤ => (ω 0 : ℝ); P].toNNReal with hvdef
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, by simp⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun (i : ℕ) (ω : ℕ → ℤ) => (ω i : ℝ))
    (P := P) hY memLp_coord iIndepFun_coord identDistrib_coord
  have hmean : ∫ ω, (ω 0 : ℝ) ∂P = 0 := by
    have := integral_coord_eq (p := p) (fun a : ℤ => (a : ℝ)) 0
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

theorem measure_unboundedEvent_pos : 0 < iidLaw p unboundedEvent := by
  obtain ⟨c, hc, hreach⟩ := clt_reach (p := p)
  have hanti : Antitone fun k : ℕ => reachEvent k k := by
    intro a b hab ω ⟨n, hn, hn2⟩
    exact ⟨n, le_trans hab hn, le_trans (by exact_mod_cast hab) hn2⟩
  rw [unboundedEvent_eq, hanti.measure_iInter
    (fun k => (measurableSet_reachEvent k k).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  refine lt_of_lt_of_le hc (le_iInf fun k => ?_)
  obtain ⟨n, hn, hcn⟩ := hreach k k
  exact hcn.trans (measure_mono fun ω hω => ⟨n, hn, hω⟩)

/-- **F2 (recurrence upward)**: `P[∃ n, S_n ≥ 1] = 1`. -/
theorem measure_exists_walkSum_ge_one : iidLaw p {ω | ∃ n, 1 ≤ walkSum n ω} = 1 := by
  have hHS := DirectedDistances.Probability.infinitePi_hs_zero_one p unboundedEvent
    measurableSet_unboundedEvent fun σ hσ => unboundedEvent_perm σ hσ
  have h1 : iidLaw p unboundedEvent = 1 := by
    rcases hHS with h0 | h1
    · exact absurd h0 (measure_unboundedEvent_pos (p := p)).ne'
    · exact h1
  have hsub : unboundedEvent ⊆ {ω | ∃ n, 1 ≤ walkSum n ω} := fun ω hω => by
    obtain ⟨n, _, hn⟩ := hω 1 0
    exact ⟨n, by exact_mod_cast hn⟩
  exact le_antisymm prob_le_one (h1 ▸ measure_mono hsub)

theorem ae_exists_walkSum_ge_one : ∀ᵐ ω ∂(iidLaw p), ∃ n, 1 ≤ walkSum n ω := by
  have hm : MeasurableSet {ω : ℕ → ℤ | ∃ n, 1 ≤ walkSum n ω} := by
    have : {ω : ℕ → ℤ | ∃ n, 1 ≤ walkSum n ω} = ⋃ n : ℕ, {ω | 1 ≤ walkSum n ω} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const (measurable_walkSum n)
  have := (prob_compl_eq_zero_iff (μ := iidLaw p) hm).2 measure_exists_walkSum_ge_one
  exact this

end CLT

end BipolarBusemann.Infrastructure.Walk.Fluct
