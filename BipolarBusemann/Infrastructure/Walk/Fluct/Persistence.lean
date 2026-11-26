/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Reversal
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The persistence bound (FL4, design F1)

`T := inf {n : S_n < 0}`; `P[T > n] ≤ σ / (√2 ν₁² √(n+1))`.
The proof follows the design (F1 (i)-(iv)): the bounded stopping time `ρ_n = σ₁ ∧ n` (`σ₁` the first
time `S > 0`) and Wald's identities give `b_n e(n) ≥ ν₁²/σ²` (`key_ineq`); the first-maximum
decomposition gives `a_n e(n+1) ≤ 1`; and `a_{n+1} = ν₁ P[T > n]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

variable {p : Measure ℤ}

theorem negEvent_anti {i j : ℕ} (hij : i ≤ j) : negEvent j ⊆ negEvent i :=
  fun _ hω k h1 h2 => hω k h1 (by omega)

theorem mem_negEvent_zero (ω : ℕ → ℤ) : ω ∈ negEvent 0 := fun i h1 h2 => by omega

/-- `ρ_n = σ₁ ∧ n`, `σ₁ = inf {i : S_i > 0}`, as the number of `i < n` with `S_j ≤ 0` for `j ≤ i`. -/
def hitTime (n : ℕ) (ω : ℕ → ℤ) : ℕ :=
  open Classical in ((Finset.range n).filter fun i => ω ∈ negEvent i).card

theorem lt_hitTime_iff (n i : ℕ) (ω : ℕ → ℤ) : i < hitTime n ω ↔ i < n ∧ ω ∈ negEvent i := by
  classical
  unfold hitTime
  constructor
  · intro h
    have hn : i < n := lt_of_lt_of_le h
      ((Finset.card_filter_le _ _).trans (by simp))
    refine ⟨hn, ?_⟩
    by_contra hc
    have hsub : (Finset.range n).filter (fun j => ω ∈ negEvent j) ⊆ Finset.range i := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]
      by_contra hji
      exact hc (negEvent_anti (by omega) hj.2)
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  · rintro ⟨hn, hω⟩
    have hsub : Finset.range (i + 1) ⊆ (Finset.range n).filter (fun j => ω ∈ negEvent j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, negEvent_anti (by omega) hω⟩
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega

theorem hitTime_le (n : ℕ) (ω : ℕ → ℤ) : hitTime n ω ≤ n := by
  classical
  unfold hitTime
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem hitTime_eq_iff (n m : ℕ) (ω : ℕ → ℤ) : hitTime n ω = m ↔
    m ≤ n ∧ (m = 0 ∨ ω ∈ negEvent (m - 1)) ∧ (m < n → ω ∉ negEvent m) := by
  constructor
  · intro h
    refine ⟨h ▸ hitTime_le n ω, ?_, fun hmn hmem => ?_⟩
    · rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact Or.inl h0
      · right
        have := (lt_hitTime_iff n (m - 1) ω).1 (by omega)
        exact this.2
    · have := (lt_hitTime_iff n m ω).2 ⟨hmn, hmem⟩
      omega
  · rintro ⟨hmn, h0, h1⟩
    have hle : hitTime n ω ≤ m := by
      by_contra hc
      push Not at hc
      have := (lt_hitTime_iff n m ω).1 hc
      exact h1 this.1 this.2
    have hge : m ≤ hitTime n ω := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · omega
      · rcases h0 with h0 | h0
        · omega
        · have := (lt_hitTime_iff n (m - 1) ω).2 ⟨by omega, h0⟩
          omega
    omega

theorem isCoordStoppingTime_hitTime (n : ℕ) :
    IsCoordStoppingTime (fun ω => ((hitTime n ω : ℕ) : ℕ∞)) := by
  intro m ω ω' h
  simp only [Set.mem_ofPred_eq, Nat.cast_inj, hitTime_eq_iff]
  have e1 : ω ∈ negEvent m ↔ ω' ∈ negEvent m := depsBelow_negEvent m ω ω' h
  have e2 : ω ∈ negEvent (m - 1) ↔ ω' ∈ negEvent (m - 1) :=
    depsBelow_negEvent (m - 1) ω ω' (fun i hi => h i (by omega))
  rw [e1, e2]

theorem walkSum_le_zero_of_mem_negEvent {k j : ℕ} {ω : ℕ → ℤ} (hω : ω ∈ negEvent k) (hj : j ≤ k) :
    walkSum j ω ≤ 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp
  · exact hω j hpos hj

theorem walkSum_hitTime_of_mem {n : ℕ} {ω : ℕ → ℤ} (hN : ω ∈ negEvent n) :
    walkSum (hitTime n ω) ω = walkSum n ω := by
  have : hitTime n ω = n := by
    rw [hitTime_eq_iff]
    refine ⟨le_rfl, ?_, fun h => absurd h (lt_irrefl _)⟩
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (negEvent_anti (by omega) hN)
  rw [this]

theorem walkSum_hitTime_of_not_mem {n : ℕ} {ω : ℕ → ℤ} (hω : ∀ i, ω i ≤ 1)
    (hN : ω ∉ negEvent n) : walkSum (hitTime n ω) ω = 1 := by
  set m := hitTime n ω with hm
  obtain ⟨hmn, h0, h1⟩ := (hitTime_eq_iff n m ω).1 hm
  have hnm : ω ∉ negEvent m := by
    rcases lt_or_eq_of_le hmn with hlt | heq
    · exact h1 hlt
    · rw [heq]; exact hN
  have hm0 : m ≠ 0 := fun h => hnm (h ▸ mem_negEvent_zero ω)
  have hprev : ω ∈ negEvent (m - 1) := h0.resolve_left hm0
  have hpos : 0 < walkSum m ω := by
    by_contra hc
    apply hnm
    intro i h1' h2'
    rcases lt_or_eq_of_le h2' with hlt | heq
    · exact walkSum_le_zero_of_mem_negEvent hprev (by omega)
    · rw [heq]; omega
  have hs : walkSum m ω = walkSum (m - 1) ω + ω (m - 1) := by
    rw [← walkSum_succ]; congr 1; omega
  have hle := walkSum_le_zero_of_mem_negEvent hprev le_rfl
  have := hω (m - 1)
  omega

/-- `e(n) = ∑_{m<n} b_m = E[σ₁ ∧ n]`. -/
def negSum (p : Measure ℤ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, negProb p i

section Analytic

variable [h : SkipFreeStepLaw p]

theorem ae_forall_le_one : ∀ᵐ ω ∂(iidLaw p), ∀ i, ω i ≤ 1 :=
  ae_all_iff.2 fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => p) i).quasiMeasurePreserving.ae h.ae_le_one

theorem integral_hitTime (n : ℕ) :
    ∫ ω, ((hitTime n ω : ℕ) : ℝ) ∂(iidLaw p) = negSum p n := by
  have hτ := isCoordStoppingTime_hitTime n
  have hN : ∀ ω, (fun ω => ((hitTime n ω : ℕ) : ℕ∞)) ω ≤ n := fun ω => by
    change ((hitTime n ω : ℕ) : ℕ∞) ≤ n
    exact_mod_cast hitTime_le n ω
  have := integral_stopInd_sum (p := p) hτ hN
  simp only [ENat.toNat_natCast] at this
  rw [← this, negSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have : stopInd (fun ω => ((hitTime n ω : ℕ) : ℕ∞)) i = (negEvent i).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    unfold stopInd
    simp only [Nat.cast_lt]
    by_cases hω : ω ∈ negEvent i
    · simp [Set.indicator_of_mem hω, (lt_hitTime_iff n i ω).2 ⟨hi', hω⟩]
    · have : ¬ i < hitTime n ω := fun hc => hω ((lt_hitTime_iff n i ω).1 hc).2
      simp [Set.indicator_of_notMem hω, this]
  rw [this, integral_indicator_const _ (measurableSet_negEvent i)]
  simp [negProb]

theorem integrable_walkSum (n : ℕ) :
    Integrable (fun ω : ℕ → ℤ => (walkSum n ω : ℝ)) (iidLaw p) := by
  simp only [walkSum, Int.cast_sum]
  exact integrable_finsetSum _ fun i _ => integrable_coord i

theorem integrable_walkSum_sq (n : ℕ) :
    Integrable (fun ω : ℕ → ℤ => (walkSum n ω : ℝ) ^ 2) (iidLaw p) := by
  have hI : Integrable (fun ω : ℕ → ℤ => (n : ℝ) * ∑ i ∈ Finset.range n, (ω i : ℝ) ^ 2)
      (iidLaw p) :=
    (integrable_finsetSum _ fun i _ => integrable_coord_sq i).const_mul _
  refine hI.mono' ((integrable_walkSum n).aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [walkSum, Int.cast_sum, norm_pow, Real.norm_eq_abs, sq_abs]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => (ω i : ℝ))

theorem key_ineq (n : ℕ) (hn : 1 ≤ n) :
    upProb p ^ 2 ≤ stepVar p * negSum p n * negProb p n := by
  set P := iidLaw p with hP
  have hNm : MeasurableSet (negEvent n) := measurableSet_negEvent n
  set b := negProb p n with hb
  have hτ := isCoordStoppingTime_hitTime n
  have hbd : ∀ ω, (fun ω => ((hitTime n ω : ℕ) : ℕ∞)) ω ≤ n := fun ω => by
    change ((hitTime n ω : ℕ) : ℕ∞) ≤ n
    exact_mod_cast hitTime_le n ω
  have W1 := wald_integral (p := p) hτ hbd
  have W2 := wald_sq_integral (p := p) hτ hbd
  simp only [ENat.toNat_natCast] at W1 W2
  rw [integral_hitTime] at W2
  -- pointwise a.e. identities
  have e1 : ∀ᵐ ω ∂P, (walkSum (hitTime n ω) ω : ℝ) =
      (negEvent n)ᶜ.indicator (fun _ => (1 : ℝ)) ω + (negEvent n).indicator (fun ω => (walkSum n ω : ℝ)) ω := by
    filter_upwards [ae_forall_le_one (p := p)] with ω hω
    by_cases hm : ω ∈ negEvent n
    · have h1 : ω ∉ (negEvent n)ᶜ := fun hc => hc hm
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem hm, walkSum_hitTime_of_mem hm]
      simp
    · have h1 : ω ∈ (negEvent n)ᶜ := hm
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hm, walkSum_hitTime_of_not_mem hω hm]
      simp
  have e2 : ∀ᵐ ω ∂P, (walkSum (hitTime n ω) ω : ℝ) ^ 2 =
      (negEvent n)ᶜ.indicator (fun _ => (1 : ℝ)) ω + (negEvent n).indicator (fun ω => (walkSum n ω : ℝ) ^ 2) ω := by
    filter_upwards [ae_forall_le_one (p := p)] with ω hω
    by_cases hm : ω ∈ negEvent n
    · have h1 : ω ∉ (negEvent n)ᶜ := fun hc => hc hm
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem hm, walkSum_hitTime_of_mem hm]
      simp
    · have h1 : ω ∈ (negEvent n)ᶜ := hm
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hm, walkSum_hitTime_of_not_mem hω hm]
      simp
  have hI1 : Integrable ((negEvent n)ᶜ.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_negEvent n).compl
  have hIS : Integrable ((negEvent n).indicator (fun ω => (walkSum n ω : ℝ))) P :=
    (integrable_walkSum n).indicator hNm
  have hIS2 : Integrable ((negEvent n).indicator (fun ω => (walkSum n ω : ℝ) ^ 2)) P :=
    (integrable_walkSum_sq n).indicator hNm
  set q : ℝ := P.real (negEvent n)ᶜ with hq
  set B : ℝ := ∫ ω, (negEvent n).indicator (fun ω => (walkSum n ω : ℝ)) ω ∂P with hB
  set A2 : ℝ := ∫ ω, (negEvent n).indicator (fun ω => (walkSum n ω : ℝ) ^ 2) ω ∂P with hA2
  have hint1 : ∫ ω, (negEvent n)ᶜ.indicator (fun _ => (1 : ℝ)) ω ∂P = q := by
    rw [integral_indicator_const _ (measurableSet_negEvent n).compl]; simp [hq]
  rw [integral_congr_ae e1, integral_add hI1 hIS, hint1] at W1
  rw [integral_congr_ae e2, integral_add hI1 hIS2, hint1] at W2
  have hqb : q = 1 - b := by
    rw [hq, hb, negProb, probReal_compl_eq_one_sub hNm]
  have hb0 : 0 ≤ b := negProb_nonneg n
  -- quadratic inequality
  have hquad : ∀ t : ℝ, 0 ≤ b * t * t + (2 * B) * t + A2 := by
    intro t
    have hpt : ∀ ω, (negEvent n).indicator (fun ω => ((walkSum n ω : ℝ) + t) ^ 2) ω =
        (negEvent n).indicator (fun ω => (walkSum n ω : ℝ) ^ 2) ω + 2 * t * (negEvent n).indicator
          (fun ω => (walkSum n ω : ℝ)) ω + t ^ 2 * (negEvent n).indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases hm : ω ∈ negEvent n <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hm]
      ring
    have hnn : 0 ≤ ∫ ω, (negEvent n).indicator (fun ω => ((walkSum n ω : ℝ) + t) ^ 2) ω ∂P :=
      integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω
    simp_rw [hpt] at hnn
    have i2 : Integrable (fun ω => 2 * t * (negEvent n).indicator
        (fun ω => (walkSum n ω : ℝ)) ω) P := hIS.const_mul _
    have i3 : Integrable (fun ω => t ^ 2 * (negEvent n).indicator (fun _ => (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hNm).const_mul _
    have i1 : Integrable (fun ω => (negEvent n).indicator (fun ω => (walkSum n ω : ℝ) ^ 2) ω +
        2 * t * (negEvent n).indicator (fun ω => (walkSum n ω : ℝ)) ω) P := hIS2.add i2
    rw [integral_add i1 i3, integral_add hIS2 i2, integral_const_mul,
      integral_const_mul, integral_indicator_const _ hNm] at hnn
    simp only [smul_eq_mul, mul_one] at hnn
    have : P.real (negEvent n) = b := rfl
    rw [this] at hnn
    nlinarith
  have hdisc := discrim_le_zero (a := b) (b := 2 * B) (c := A2) (fun x => by nlinarith [hquad x])
  unfold discrim at hdisc
  have hBq : B = -q := by linarith
  -- ν₁ ≤ q
  have hν : upProb p ≤ q := by
    have hsub : {ω : ℕ → ℤ | ω 0 = 1} ⊆ (negEvent n)ᶜ := by
      intro ω hω hmem
      have h1 := hmem 1 le_rfl hn
      have h2 : ω 0 = 1 := hω
      simp [walkSum, h2] at h1
    have h1 : P.real {ω : ℕ → ℤ | ω 0 = 1} = upProb p := by
      have := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) 0).measure_preimage
        (measurableSet_singleton (1 : ℤ)).nullMeasurableSet
      simp only [Measure.real, upProb]
      congr 1
    calc upProb p = P.real {ω : ℕ → ℤ | ω 0 = 1} := h1.symm
      _ ≤ q := measureReal_mono hsub
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hA2le : A2 ≤ stepVar p * negSum p n := by linarith
  have hν0 := SkipFreeStepLaw.upProb_pos (p := p)
  have hqq : q ^ 2 ≤ A2 * b := by nlinarith
  calc upProb p ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hν0.le hν 2
    _ ≤ A2 * b := hqq
    _ ≤ stepVar p * negSum p n * b := mul_le_mul_of_nonneg_right hA2le hb0

end Analytic

/-- `{S_i ≥ 0, 0 ≤ i ≤ n}` = `{T > n}`. -/
def nonnegEvent (n : ℕ) : Set (ℕ → ℤ) := {ω | ∀ i, i ≤ n → 0 ≤ walkSum i ω}

theorem depsBelow_nonnegEvent (n : ℕ) : DepsBelow n (nonnegEvent n) := by
  intro ω ω' h
  simp only [nonnegEvent, Set.mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [walkSum_congr (m := i) (fun l hl => h l (by omega))]

theorem measurableSet_nonnegEvent (n : ℕ) : MeasurableSet (nonnegEvent n) :=
  (depsBelow_nonnegEvent n).measurableSet

/-- `P[T > n]` for `T = inf {n : S_n < 0}`. -/
def persistProb (p : Measure ℤ) (n : ℕ) : ℝ := (iidLaw p).real (nonnegEvent n)

theorem persistProb_nonneg (n : ℕ) : 0 ≤ persistProb p n := measureReal_nonneg

section Persist

variable [h : SkipFreeStepLaw p]

theorem posEvent_succ_ae (n : ℕ) :
    posEvent (n + 1) =ᵐ[iidLaw p] {ω : ℕ → ℤ | ω 0 = 1} ∩ shiftN 1 ⁻¹' nonnegEvent n := by
  filter_upwards [ae_forall_le_one (p := p)] with ω hω
  simp only [eq_iff_iff, posEvent, nonnegEvent, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Set.mem_preimage]
  have hs : ∀ j, walkSum (1 + j) ω = ω 0 + walkSum j (shiftN 1 ω) := fun j => by
    rw [walkSum_add_shift]; simp [walkSum]
  constructor
  · intro hpos
    have h1 := hpos 1 le_rfl (by omega)
    simp only [walkSum, Finset.sum_range_one] at h1
    have h0 : ω 0 = 1 := by have := hω 0; omega
    refine ⟨h0, fun j hj => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · have := hpos (1 + j) (by omega) (by omega)
      rw [hs j, h0] at this
      omega
  · rintro ⟨h0, hnn⟩ i hi1 hin
    have := hnn (i - 1) (by omega)
    have e := hs (i - 1)
    rw [show 1 + (i - 1) = i by omega] at e
    rw [e, h0]
    omega

theorem posProb_succ (n : ℕ) : posProb p (n + 1) = upProb p * persistProb p n := by
  have h1 := measure_congr (posEvent_succ_ae (p := p) n)
  have h2 : iidLaw p ({ω : ℕ → ℤ | ω 0 = 1} ∩ shiftN 1 ⁻¹' nonnegEvent n) =
      iidLaw p {ω : ℕ → ℤ | ω 0 = 1} * iidLaw p (nonnegEvent n) := by
    refine prob_inter_shiftN p (m := 1) ?_ ?_ 0 (measurableSet_nonnegEvent n)
    · intro ω ω' hh
      simp only [Set.mem_ofPred_eq, hh 0 (by omega)]
    · exact (measurable_pi_apply (0 : ℕ) (measurableSet_singleton (1 : ℤ)) :
        MeasurableSet ((fun ω : ℕ → ℤ => ω 0) ⁻¹' {1}))
  have h3 : iidLaw p {ω : ℕ → ℤ | ω 0 = 1} = p {1} := by
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) 0).measure_preimage
      (measurableSet_singleton (1 : ℤ)).nullMeasurableSet
    exact this
  simp only [posProb, persistProb, upProb, Measure.real]
  rw [h1, h2, h3, ENNReal.toReal_mul]

/-- `a_n e(n+1) ≤ 1`. -/
theorem posProb_mul_negSum_le (n : ℕ) : posProb p n * negSum p (n + 1) ≤ 1 := by
  have h1 := sum_posProb_mul_negProb (p := p) n
  have h2 : ∑ k ∈ Finset.range (n + 1), posProb p n * negProb p (n - k) ≤
      ∑ k ∈ Finset.range (n + 1), posProb p k * negProb p (n - k) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
      (posProb_anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) (negProb_nonneg _)
  rw [h1, ← Finset.mul_sum] at h2
  have h3 : ∑ k ∈ Finset.range (n + 1), negProb p (n - k) = negSum p (n + 1) := by
    rw [negSum]
    exact Finset.sum_range_reflect (fun i => negProb p i) (n + 1)
  rw [h3] at h2
  exact h2

end Persist

section Bound

variable [h : SkipFreeStepLaw p]

omit h in
theorem negSum_zero : negSum p 0 = 0 := by simp [negSum]

omit h in
theorem negSum_succ (n : ℕ) : negSum p (n + 1) = negSum p n + negProb p n := by
  simp [negSum, Finset.sum_range_succ]

theorem negSum_one : negSum p 1 = 1 := by simp [negSum_succ, negSum_zero]

omit h in
theorem negSum_nonneg (n : ℕ) : 0 ≤ negSum p n :=
  Finset.sum_nonneg fun i _ => negProb_nonneg i

omit h in
theorem negSum_mono : Monotone (negSum p) :=
  monotone_nat_of_le_succ fun n => by rw [negSum_succ]; linarith [negProb_nonneg (p := p) n]

/-- `c₀ = ν₁² / σ²`. -/
def persistC0 (p : Measure ℤ) : ℝ := upProb p ^ 2 / stepVar p

theorem persistC0_pos : 0 < persistC0 p :=
  div_pos (pow_pos SkipFreeStepLaw.upProb_pos 2) SkipFreeStepLaw.stepVar_pos

theorem persistC0_le_half : persistC0 p ≤ 1 / 2 := by
  have h1 := SkipFreeStepLaw.two_upProb_le_stepVar (p := p)
  have h2 := SkipFreeStepLaw.upProb_le_one (p := p)
  have h3 := SkipFreeStepLaw.upProb_pos (p := p)
  have h4 := SkipFreeStepLaw.stepVar_pos (p := p)
  rw [persistC0, div_le_iff₀ h4]
  nlinarith

theorem persistC0_le_negSum_mul (n : ℕ) (hn : 1 ≤ n) :
    persistC0 p ≤ negSum p n * negProb p n := by
  have := key_ineq (p := p) n hn
  rw [persistC0, div_le_iff₀ SkipFreeStepLaw.stepVar_pos]
  linarith

theorem two_mul_persistC0_mul_le_negSum_sq (n : ℕ) :
    2 * persistC0 p * n ≤ negSum p n ^ 2 := by
  have hc := persistC0_le_half (p := p)
  induction n with
  | zero => simp [negSum_zero]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [negSum_one]; linarith
    · have h1 := persistC0_le_negSum_mul (p := p) n hn
      rw [negSum_succ]
      have hb := negProb_nonneg (p := p) n
      push_cast
      nlinarith [sq_nonneg (negProb p n)]

theorem persistProb_sq_bound (n : ℕ) :
    persistProb p n ^ 2 * (2 * upProb p ^ 4 * (n + 1)) ≤ stepVar p := by
  have hν := SkipFreeStepLaw.upProb_pos (p := p)
  have hσ := SkipFreeStepLaw.stepVar_pos (p := p)
  have ha := posProb_mul_negSum_le (p := p) (n + 1)
  have hmono := negSum_mono (p := p) (Nat.le_succ (n + 1))
  have hpos := posProb_nonneg (p := p) (n + 1)
  have h1 : posProb p (n + 1) * negSum p (n + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmono hpos).trans ha
  have h2 := two_mul_persistC0_mul_le_negSum_sq (p := p) (n + 1)
  have h3 : (posProb p (n + 1) * negSum p (n + 1)) ^ 2 ≤ 1 :=
    pow_le_one₀ (mul_nonneg hpos (negSum_nonneg _)) h1
  have h4 : posProb p (n + 1) ^ 2 * (2 * persistC0 p * (n + 1 : ℕ)) ≤ 1 := by
    calc _ ≤ posProb p (n + 1) ^ 2 * negSum p (n + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (posProb p (n + 1) * negSum p (n + 1)) ^ 2 := by ring
      _ ≤ 1 := h3
  rw [posProb_succ, persistC0] at h4
  push_cast at h4
  have : upProb p ^ 2 * persistProb p n ^ 2 * (2 * (upProb p ^ 2 / stepVar p) * (n + 1)) =
      persistProb p n ^ 2 * (2 * upProb p ^ 4 * (n + 1)) / stepVar p := by
    field_simp
  rw [mul_pow, this, div_le_one hσ] at h4
  exact h4

/-- The persistence constant `C₀ = σ / (√2 ν₁²)`. -/
def persistConst (p : Measure ℤ) : ℝ := √(stepVar p) / (√2 * upProb p ^ 2)

theorem persistConst_pos : 0 < persistConst p := by
  have := SkipFreeStepLaw.upProb_pos (p := p)
  have := SkipFreeStepLaw.stepVar_pos (p := p)
  unfold persistConst; positivity

/-- **F1 (persistence)**: `P[T > n] ≤ σ / (√2 ν₁² √(n+1))`. -/
theorem persistProb_le (n : ℕ) : persistProb p n ≤ persistConst p / √(n + 1) := by
  have hν := SkipFreeStepLaw.upProb_pos (p := p)
  have hσ := SkipFreeStepLaw.stepVar_pos (p := p)
  have h0 := persistProb_nonneg (p := p) n
  have hsq := persistProb_sq_bound (p := p) n
  have hn1 : (0 : ℝ) < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  unfold persistConst
  rw [div_div, le_div_iff₀ (by positivity)]
  refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
  have e : (persistProb p n * (√2 * upProb p ^ 2 * √((n : ℝ) + 1))) ^ 2 =
      persistProb p n ^ 2 * (2 * upProb p ^ 4 * ((n : ℝ) + 1)) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  rw [e]; exact hsq

end Bound

/-- The first time the walk is negative, `T = inf {n : S_n < 0}` (`⊤` if there is none). -/
def negTime (ω : ℕ → ℤ) : ℕ∞ := sInf (((↑) : ℕ → ℕ∞) '' {i : ℕ | walkSum i ω < 0})

theorem lt_negTime_iff (n : ℕ) (ω : ℕ → ℤ) : (n : ℕ∞) < negTime ω ↔ ω ∈ nonnegEvent n := by
  unfold negTime nonnegEvent
  rw [lt_sInf_iff]
  constructor
  · rintro ⟨b, hb1, hb2⟩ i hi
    by_contra hc
    have hlt : walkSum i ω < 0 := not_le.1 hc
    have h4 : b ≤ (i : ℕ∞) := hb2 ⟨i, hlt, rfl⟩
    have h5 : (n : ℕ∞) < i := lt_of_lt_of_le hb1 h4
    have : n < i := by exact_mod_cast h5
    omega
  · intro h
    refine ⟨((n + 1 : ℕ) : ℕ∞), by exact_mod_cast Nat.lt_succ_self n, ?_⟩
    rintro x ⟨i, hi, rfl⟩
    have hlt : walkSum i ω < 0 := hi
    have : n + 1 ≤ i := by
      by_contra hc
      exact absurd (h i (by omega)) (not_le.2 hlt)
    exact_mod_cast this

theorem measure_lt_negTime (n : ℕ) :
    iidLaw p {ω | (n : ℕ∞) < negTime ω} = iidLaw p (nonnegEvent n) := by
  congr 1; ext ω; exact lt_negTime_iff n ω

theorem measurableSet_lt_negTime (n : ℕ) : MeasurableSet {ω | (n : ℕ∞) < negTime ω} := by
  have : {ω | (n : ℕ∞) < negTime ω} = nonnegEvent n := by ext ω; exact lt_negTime_iff n ω
  rw [this]; exact measurableSet_nonnegEvent n

section Bound2

variable [h : SkipFreeStepLaw p]

theorem real_measure_lt_negTime_le (n : ℕ) :
    (iidLaw p).real {ω | (n : ℕ∞) < negTime ω} ≤ persistConst p / √(n + 1) := by
  rw [Measure.real, measure_lt_negTime]
  exact persistProb_le n

/-- `T < ∞` almost surely. -/
theorem ae_negTime_ne_top : ∀ᵐ ω ∂(iidLaw p), negTime ω ≠ ⊤ := by
  have hle : ∀ n : ℕ, (iidLaw p).real {ω | negTime ω = ⊤} ≤ persistConst p / √(n + 1) := by
    intro n
    refine le_trans (measureReal_mono ?_) (real_measure_lt_negTime_le n)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hω]; exact ENat.natCast_lt_top n
  have ht : Filter.Tendsto (fun n : ℕ => persistConst p / √((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine Real.tendsto_sqrt_atTop.comp ?_
    exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h0 : (iidLaw p).real {ω | negTime ω = ⊤} ≤ 0 :=
    ge_of_tendsto' ht hle
  have h1 : iidLaw p {ω | negTime ω = ⊤} = 0 := by
    have := measureReal_eq_zero_iff (μ := iidLaw p) (s := {ω | negTime ω = ⊤})
    exact this.1 (le_antisymm h0 measureReal_nonneg)
  rw [ae_iff]
  simpa using h1

theorem sum_inv_sqrt_le (n : ℕ) : ∑ j ∈ Finset.range n, 1 / √((j : ℝ) + 1) ≤ 2 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha := Real.sqrt_nonneg (n : ℝ)
    have hb : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have ha2 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hb2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    push_cast
    have : 1 / √((n : ℝ) + 1) ≤ 2 * √((n : ℝ) + 1) - 2 * √(n : ℝ) := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (√(n : ℝ) - √((n : ℝ) + 1))]
    linarith

/-- `∑_{j<n} P[T > j] ≤ 2 C₀ √n`. -/
theorem sum_persistProb_le (n : ℕ) :
    ∑ j ∈ Finset.range n, persistProb p j ≤ 2 * persistConst p * √n := by
  calc ∑ j ∈ Finset.range n, persistProb p j
      ≤ ∑ j ∈ Finset.range n, persistConst p * (1 / √((j : ℝ) + 1)) :=
        Finset.sum_le_sum fun j _ => by
          have := persistProb_le (p := p) j
          rwa [← mul_one_div] at this
    _ = persistConst p * ∑ j ∈ Finset.range n, 1 / √((j : ℝ) + 1) := by rw [Finset.mul_sum]
    _ ≤ persistConst p * (2 * √n) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le n) persistConst_pos.le
    _ = 2 * persistConst p * √n := by ring

end Bound2

end BipolarBusemann.Infrastructure.Walk.Fluct
