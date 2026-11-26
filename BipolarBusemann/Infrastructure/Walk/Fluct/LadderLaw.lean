/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Ladder
public import BipolarBusemann.Infrastructure.Walk.Fluct.Recurrence

/-!
# The Green function and the law of the first ladder height (FL7, design F4)

For a `SkipFreeStepLaw p`, with `T = negTime`, `H_1 = -S_T` (`ladderHeight 1`):

* `greenFun p e = ∑_t P[S_t = e, T > t] = (p{1})⁻¹` for every `e ≥ 0` (`greenFun_eq_inv`): reversal
  turns the sum into the expected number of visits to `e` before reaching `e + 1`, the strong Markov
  property at the (a.s. finite, by recurrence) first time `S ≥ e` shows that it does not depend on `e`,
  and `P[H_1 = j] = g(0) · p{a ≤ -j}` together with `∑_j P[H_1 = j] = 1` and `∑_{j ≥ 1} p{a ≤ -j} = p{1}`
  identifies `g(0)`;
* the exact law `P[H_1 = j] = p{a ≤ -j} / p{1}` (`measure_ladderHeight_one_eq_div`, `ladderLaw_eq`),
  `∑_j P[H_1 = j] = 1` (`hasSum_ladderLaw`);
* `E[H_1] = ∑_j j P[H_1 = j] = σ² / (2 ν₁)` (`hasSum_mul_ladderLaw`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

variable {p : Measure ℤ}

/-! ### Restarting at a stopping time -/

/-- The walk restarted at the stopping time `τ`. -/
def stopShift (τ : (ℕ → ℤ) → ℕ∞) (ω : ℕ → ℤ) : ℕ → ℤ := shiftN (τ ω).toNat ω

theorem measurable_toNat_stopping {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) :
    Measurable fun ω => (τ ω).toNat := by
  refine measurable_to_countable' fun n => ?_
  have : (fun ω => (τ ω).toNat) ⁻¹' {n} =
      {ω | τ ω = n} ∪ {ω | τ ω = ⊤ ∧ n = 0} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases ht : τ ω = ⊤
      · right; refine ⟨ht, ?_⟩; rw [ht] at h; simpa using h.symm
      · left; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 ht
        rw [← hm] at h ⊢; simpa using h
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; simp
      · rw [h1, h2]; simp
  rw [this]
  refine (hτ.measurableSet_eq n).union ?_
  by_cases hn : n = 0
  · simpa [hn] using hτ.measurableSet_top
  · simp [hn]

theorem measurable_stopShift {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) :
    Measurable (stopShift τ) := by
  refine Measurable.of_eval fun i => ?_
  have hg : Measurable fun ω => (τ ω).toNat := measurable_toNat_stopping hτ
  have : (fun ω => stopShift τ ω i) = (fun q : ℕ × (ℕ → ℤ) => q.2 (q.1 + i)) ∘
      (fun ω => ((τ ω).toNat, ω)) := rfl
  rw [this]
  refine Measurable.comp ?_ (hg.prodMk measurable_id)
  exact measurable_from_prod_countable_right fun n => measurable_pi_apply (n + i)

theorem measure_stopShift_preimage (ν : Measure ℤ) [IsProbabilityMeasure ν] {τ : (ℕ → ℤ) → ℕ∞}
    (hfin : ∀ᵐ ω ∂iidLaw ν, τ ω ≠ ⊤) {A B : Set (ℕ → ℤ)}
    (hA : ∀ n : ℕ, DepsBelow n (A ∩ {ω | τ ω = n})) (hB : MeasurableSet B) :
    iidLaw ν (A ∩ stopShift τ ⁻¹' B) = iidLaw ν A * iidLaw ν B := by
  have h := strongMarkov_inter ν hA hB
  have hnull : iidLaw ν {ω | τ ω ≠ ⊤}ᶜ = 0 := ae_iff.1 hfin
  have e1 : A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B} =
      (A ∩ stopShift τ ⁻¹' B) ∩ {ω | τ ω ≠ ⊤} := by
    ext ω; simp [stopShift, and_assoc, and_comm]
  rw [e1, measure_inter_conull hnull, measure_inter_conull hnull] at h
  exact h

theorem map_stopShift (ν : Measure ℤ) [IsProbabilityMeasure ν] {τ : (ℕ → ℤ) → ℕ∞}
    (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ω ∂iidLaw ν, τ ω ≠ ⊤) :
    (iidLaw ν).map (stopShift τ) = iidLaw ν := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (measurable_stopShift hτ) hB]
  have := measure_stopShift_preimage ν hfin (A := Set.univ)
    (fun n => by simpa using hτ n) hB
  simpa using this

theorem lintegral_stopShift (ν : Measure ℤ) [IsProbabilityMeasure ν] {τ : (ℕ → ℤ) → ℕ∞}
    (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ω ∂iidLaw ν, τ ω ≠ ⊤) {F : (ℕ → ℤ) → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ ω, F (stopShift τ ω) ∂(iidLaw ν) = ∫⁻ ω, F ω ∂(iidLaw ν) := by
  rw [← lintegral_map hF (measurable_stopShift hτ), map_stopShift ν hτ hfin]


/-! ### The first time the walk reaches a level -/

/-- The first time `S_i ≥ e` (`⊤` if there is none). -/
def hitGe (e : ℕ) (ω : ℕ → ℤ) : ℕ∞ := sInf (((↑) : ℕ → ℕ∞) '' {i : ℕ | (e : ℤ) ≤ walkSum i ω})

theorem lt_hitGe_iff (e n : ℕ) (ω : ℕ → ℤ) :
    (n : ℕ∞) < hitGe e ω ↔ ∀ i, i ≤ n → walkSum i ω < e := by
  unfold hitGe
  rw [lt_sInf_iff]
  constructor
  · rintro ⟨b, hb1, hb2⟩ i hi
    by_contra hc
    have h4 : b ≤ (i : ℕ∞) := hb2 ⟨i, not_lt.1 hc, rfl⟩
    have h5 : (n : ℕ∞) < i := lt_of_lt_of_le hb1 h4
    have : n < i := by exact_mod_cast h5
    omega
  · intro h
    refine ⟨((n + 1 : ℕ) : ℕ∞), by exact_mod_cast Nat.lt_succ_self n, ?_⟩
    rintro x ⟨i, hi, rfl⟩
    have : n + 1 ≤ i := by
      by_contra hc
      exact absurd (h i (by omega)) (not_lt.2 hi)
    exact_mod_cast this

theorem hitGe_eq_iff (e n : ℕ) (ω : ℕ → ℤ) :
    hitGe e ω = n ↔ (n = 0 ∨ ∀ i, i ≤ n - 1 → walkSum i ω < e) ∧
      ¬ ∀ i, i ≤ n → walkSum i ω < e := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exact Or.inl h0
      · right
        rw [← lt_hitGe_iff, h]
        exact_mod_cast Nat.sub_lt hpos one_pos
    · rw [← lt_hitGe_iff, h]; exact lt_irrefl _
  · rintro ⟨h1, h2⟩
    have hle : hitGe e ω ≤ n := by
      by_contra hc
      exact h2 ((lt_hitGe_iff e n ω).1 (not_le.1 hc))
    have hne : hitGe e ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
    have hmn : m ≤ n := by rw [← hm] at hle; exact_mod_cast hle
    rcases h1 with h0 | h1
    · rw [← hm]; congr 1; omega
    · have := (lt_hitGe_iff e (n - 1) ω).2 h1
      rw [← hm] at this
      have : n - 1 < m := by exact_mod_cast this
      rw [← hm]; congr 1; omega

theorem isCoordStoppingTime_hitGe (e : ℕ) : IsCoordStoppingTime (hitGe e) := by
  intro n ω ω' h
  simp only [Set.mem_ofPred_eq, hitGe_eq_iff]
  have e1 : (∀ i, i ≤ n → walkSum i ω < e) ↔ ∀ i, i ≤ n → walkSum i ω' < e :=
    forall_congr' fun i => forall_congr' fun hi => by
      rw [walkSum_congr (m := i) (fun l hl => h l (by omega))]
  have e2 : (∀ i, i ≤ n - 1 → walkSum i ω < e) ↔ ∀ i, i ≤ n - 1 → walkSum i ω' < e :=
    forall_congr' fun i => forall_congr' fun hi => by
      rw [walkSum_congr (m := i) (fun l hl => h l (by omega))]
  rw [e1, e2]

theorem walkSum_lt_of_lt_hitGe {e n j : ℕ} {ω : ℕ → ℤ} (h : hitGe e ω = n) (hj : j < n) :
    walkSum j ω < e := by
  rw [hitGe_eq_iff] at h
  rcases h.1 with h0 | h1
  · omega
  · exact h1 j (by omega)

theorem hitGe_le_of_le_walkSum {e t : ℕ} {ω : ℕ → ℤ} (h : (e : ℤ) ≤ walkSum t ω) :
    hitGe e ω ≤ t := by
  by_contra hc
  exact absurd ((lt_hitGe_iff e t ω).1 (not_le.1 hc) t le_rfl) (not_lt.2 h)

theorem walkSum_hitGe {e n : ℕ} {ω : ℕ → ℤ} (hω : ∀ i, ω i ≤ 1) (h : hitGe e ω = n) :
    walkSum n ω = e := by
  have h' := h
  rw [hitGe_eq_iff] at h'
  obtain ⟨h1, h2⟩ := h'
  simp only [not_forall, not_lt] at h2
  obtain ⟨i, hi, hge⟩ := h2
  rcases h1 with h0 | h1
  · subst h0
    have : i = 0 := by omega
    subst this
    simp at hge ⊢; omega
  · have hin : i = n := by
      by_contra hne
      exact absurd (h1 i (by omega)) (not_lt.2 hge)
    have hi0 : i ≠ 0 := by
      rintro rfl; exact absurd (h1 0 (by omega)) (not_lt.2 hge)
    subst hin
    have h3 := h1 (i - 1) le_rfl
    have hs : walkSum i ω = walkSum (i - 1) ω + ω (i - 1) := by
      rw [← walkSum_succ]; congr 1; omega
    have := hω (i - 1)
    omega

theorem measure_unboundedEvent_eq_one [h : SkipFreeStepLaw p] : iidLaw p unboundedEvent = 1 := by
  have hHS := DirectedDistances.Probability.infinitePi_hs_zero_one p unboundedEvent
    measurableSet_unboundedEvent fun σ hσ => unboundedEvent_perm σ hσ
  rcases hHS with h0 | h1
  · exact absurd h0 (measure_unboundedEvent_pos (p := p)).ne'
  · exact h1

theorem ae_exists_le_walkSum [SkipFreeStepLaw p] (e : ℕ) :
    ∀ᵐ ω ∂(iidLaw p), ∃ n, (e : ℤ) ≤ walkSum n ω := by
  have hm : MeasurableSet unboundedEvent := measurableSet_unboundedEvent
  have := (prob_compl_eq_zero_iff (μ := iidLaw p) hm).2 measure_unboundedEvent_eq_one
  filter_upwards [this] with ω hω
  obtain ⟨n, _, hn⟩ := hω e 0
  exact ⟨n, hn⟩

theorem ae_hitGe_ne_top [SkipFreeStepLaw p] (e : ℕ) : ∀ᵐ ω ∂(iidLaw p), hitGe e ω ≠ ⊤ := by
  filter_upwards [ae_exists_le_walkSum (p := p) e] with ω ⟨n, hn⟩
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) (hitGe_le_of_le_walkSum hn)


/-! ### The Green function -/

/-- `{S_t = e, S_j ≤ e for j ≤ t}`. -/
def visitEvent (e t : ℕ) : Set (ℕ → ℤ) := {ω | walkSum t ω = e ∧ ∀ j, j ≤ t → walkSum j ω ≤ e}

theorem depsBelow_visitEvent (e t : ℕ) : DepsBelow t (visitEvent e t) := by
  intro ω ω' h
  simp only [visitEvent, Set.mem_ofPred_eq]
  rw [walkSum_congr (m := t) h]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj => ?_)
  rw [walkSum_congr (m := j) (fun l hl => h l (by omega))]

theorem measurableSet_visitEvent (e t : ℕ) : MeasurableSet (visitEvent e t) :=
  (depsBelow_visitEvent e t).measurableSet

/-- `{S_t = e, T > t}`. -/
def greenEvent (e t : ℕ) : Set (ℕ → ℤ) := nonnegEvent t ∩ {ω | walkSum t ω = e}

theorem depsBelow_greenEvent (e t : ℕ) : DepsBelow t (greenEvent e t) := by
  intro ω ω' h
  simp only [greenEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [walkSum_congr (m := t) h, depsBelow_nonnegEvent t ω ω' h]

theorem measurableSet_greenEvent (e t : ℕ) : MeasurableSet (greenEvent e t) :=
  (depsBelow_greenEvent e t).measurableSet

theorem revSeq_preimage_visitEvent (e t : ℕ) :
    revSeq t ⁻¹' visitEvent e t = greenEvent e t := by
  ext ω
  simp only [Set.mem_preimage, visitEvent, greenEvent, nonnegEvent, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  have h0 := walkSum_revSeq t ω t le_rfl
  simp only [Nat.sub_self, walkSum_zero, sub_zero] at h0
  constructor
  · rintro ⟨h1, h2⟩
    rw [h0] at h1
    refine ⟨fun i hi => ?_, h1⟩
    have := h2 (t - i) (by omega)
    rw [walkSum_revSeq t ω _ (by omega), show t - (t - i) = i by omega] at this
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h0]; exact h2, fun j hj => ?_⟩
    rw [walkSum_revSeq t ω _ hj]
    have := h1 (t - j) (by omega)
    omega

/-- Reversal: `P[S_t = e, T > t] = P[S_t = e, S_j ≤ e (j ≤ t)]`. -/
theorem measure_greenEvent_eq_visitEvent [IsProbabilityMeasure p] (e t : ℕ) :
    iidLaw p (greenEvent e t) = iidLaw p (visitEvent e t) := by
  rw [← revSeq_preimage_visitEvent,
    (measurePreserving_revSeq (p := p) t).measure_preimage
      (measurableSet_visitEvent e t).nullMeasurableSet]

/-- `g(e) = ∑_t P[S_t = e, T > t]`. -/
def greenFun (p : Measure ℤ) (e : ℕ) : ℝ≥0∞ := ∑' t, iidLaw p (greenEvent e t)

/-- The right-hand version: the expected number of visits to `e` before reaching `e + 1`. -/
def visitFun (p : Measure ℤ) (e : ℕ) : ℝ≥0∞ := ∑' t, iidLaw p (visitEvent e t)

theorem greenFun_eq_visitFun [IsProbabilityMeasure p] (e : ℕ) : greenFun p e = visitFun p e :=
  tsum_congr fun t => measure_greenEvent_eq_visitEvent e t

/-- The number of visits. -/
def visitCount (e : ℕ) (ω : ℕ → ℤ) : ℝ≥0∞ := ∑' t, (visitEvent e t).indicator 1 ω

theorem measurable_visitCount (e : ℕ) : Measurable (visitCount e) :=
  Measurable.tsum fun t => (measurable_one.indicator (measurableSet_visitEvent e t))

theorem lintegral_visitCount [IsProbabilityMeasure p] (e : ℕ) :
    ∫⁻ ω, visitCount e ω ∂(iidLaw p) = visitFun p e := by
  unfold visitCount visitFun
  rw [lintegral_tsum fun t => (measurable_one.indicator
    (measurableSet_visitEvent e t)).aemeasurable]
  exact tsum_congr fun t => lintegral_indicator_one (measurableSet_visitEvent e t)

theorem mem_visitEvent_shift_iff {e n : ℕ} {ω : ℕ → ℤ} (hω : ∀ i, ω i ≤ 1) (h : hitGe e ω = n)
    (s : ℕ) : ω ∈ visitEvent e (s + n) ↔ shiftN n ω ∈ visitEvent 0 s := by
  have hn := walkSum_hitGe hω h
  have hs : ∀ j, walkSum (n + j) ω = e + walkSum j (shiftN n ω) := fun j => by
    rw [walkSum_add_shift, hn]
  simp only [visitEvent, Set.mem_ofPred_eq, Nat.cast_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun j hj => ?_⟩
    · have := hs s; rw [add_comm s n] at h1; omega
    · have := h2 (n + j) (by omega)
      have := hs j
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun j hj => ?_⟩
    · have := hs s; rw [add_comm s n]; omega
    · rcases lt_trichotomy j n with hjn | rfl | hjn
      · have := walkSum_lt_of_lt_hitGe h hjn; omega
      · omega
      · have := h2 (j - n) (by omega)
        have := hs (j - n)
        rw [show n + (j - n) = j by omega] at this
        omega

theorem not_mem_visitEvent_of_lt {e n t : ℕ} {ω : ℕ → ℤ} (h : hitGe e ω = n) (ht : t < n) :
    ω ∉ visitEvent e t := by
  rintro ⟨h1, _⟩
  have := hitGe_le_of_le_walkSum (e := e) (t := t) (by rw [h1])
  rw [h] at this
  have : n ≤ t := by exact_mod_cast this
  omega

theorem visitCount_eq_shift {e n : ℕ} {ω : ℕ → ℤ} (hω : ∀ i, ω i ≤ 1) (h : hitGe e ω = n) :
    visitCount e ω = visitCount 0 (shiftN n ω) := by
  unfold visitCount
  set f : ℕ → ℝ≥0∞ := fun t => (visitEvent e t).indicator (1 : (ℕ → ℤ) → ℝ≥0∞) ω with hf
  have h1 : ∑ i ∈ Finset.range n, f i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [hf]
      rw [Set.indicator_of_notMem (not_mem_visitEvent_of_lt h (Finset.mem_range.1 hi))]
  have h2 : ∑ i ∈ Finset.range n, f i + ∑' i, f (i + n) = ∑' i, f i :=
    Summable.sum_add_tsum_nat_add' CompleteLattice.summable
  rw [h1, zero_add] at h2
  rw [← h2]
  refine tsum_congr fun s => ?_
  simp only [hf]
  by_cases hm : ω ∈ visitEvent e (s + n)
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((mem_visitEvent_shift_iff hω h s).1 hm)]; rfl
  · rw [Set.indicator_of_notMem hm,
      Set.indicator_of_notMem (fun h' => hm ((mem_visitEvent_shift_iff hω h s).2 h'))]

theorem visitFun_const [SkipFreeStepLaw p] (e : ℕ) : visitFun p e = visitFun p 0 := by
  rw [← lintegral_visitCount, ← lintegral_visitCount]
  have hfin := ae_hitGe_ne_top (p := p) e
  have h1 : ∀ᵐ ω ∂(iidLaw p), visitCount e ω = visitCount 0 (stopShift (hitGe e) ω) := by
    filter_upwards [hfin, ae_forall_le_one (p := p)] with ω h1 h2
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1
    unfold stopShift
    rw [← hn, ENat.toNat_natCast]
    exact visitCount_eq_shift h2 hn.symm
  rw [lintegral_congr_ae h1]
  exact lintegral_stopShift p (isCoordStoppingTime_hitGe e) hfin (measurable_visitCount 0)

theorem greenFun_const [SkipFreeStepLaw p] (e : ℕ) : greenFun p e = greenFun p 0 := by
  rw [greenFun_eq_visitFun, greenFun_eq_visitFun, visitFun_const]


/-! ### The law of `H_1` in terms of the Green function -/

theorem measure_coord_eq [IsProbabilityMeasure p] (a : ℤ) (t : ℕ) : iidLaw p {ω | ω t = a} = p {a} := by
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) t).measure_preimage
    (measurableSet_singleton a).nullMeasurableSet
  exact this

theorem p_Iic_eq_tsum (j : ℤ) : p (Set.Iic j) = ∑' e : ℕ, p {j - e} := by
  have : Set.Iic j = ⋃ e : ℕ, {j - (e : ℤ)} := by
    ext x
    simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hx; exact ⟨(j - x).toNat, by omega⟩
    · rintro ⟨e, rfl⟩; omega
  rw [this, measure_iUnion]
  · intro a b hab
    refine Set.disjoint_singleton.2 fun h => hab ?_
    omega
  · exact fun _ => measurableSet_singleton _

theorem nonneg_greenEvent_decomp (t' : ℕ) {j : ℕ} (hj : 1 ≤ j) (ω : ℕ → ℤ) :
    (negTime ω = (t' + 1 : ℕ) ∧ walkSum (t' + 1) ω = -(j : ℤ)) ↔
      ∃ e : ℕ, ω ∈ greenEvent e t' ∩ {ω | ω t' = -(e : ℤ) - j} := by
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, greenEvent]
  rw [negTime_eq_iff]
  simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 := h1 t' le_rfl
    refine ⟨(walkSum t' ω).toNat, ⟨h1, ?_⟩, ?_⟩
    · omega
    · rw [walkSum_succ] at h3; omega
  · rintro ⟨e, ⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · intro h
      have := h (t' + 1) le_rfl
      rw [walkSum_succ] at this; omega
    · rw [walkSum_succ]; omega

theorem measure_negTime_eq (t' : ℕ) {j : ℕ} (hj : 1 ≤ j) [IsProbabilityMeasure p] :
    iidLaw p {ω | negTime ω = (t' + 1 : ℕ) ∧ walkSum (t' + 1) ω = -(j : ℤ)} =
      ∑' e : ℕ, iidLaw p (greenEvent e t') * p {-(e : ℤ) - j} := by
  have hset : {ω | negTime ω = (t' + 1 : ℕ) ∧ walkSum (t' + 1) ω = -(j : ℤ)} =
      ⋃ e : ℕ, (greenEvent e t' ∩ {ω | ω t' = -(e : ℤ) - j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact nonneg_greenEvent_decomp t' hj ω
  rw [hset, measure_iUnion]
  · refine tsum_congr fun e => ?_
    have e1 : {ω : ℕ → ℤ | ω t' = -(e : ℤ) - j} = shiftN t' ⁻¹' {ω : ℕ → ℤ | ω 0 = -(e : ℤ) - j} := by
      ext ω; simp [shiftN]
    rw [e1]
    have := prob_inter_shiftN p (depsBelow_greenEvent e t') (measurableSet_greenEvent e t') 0
      (B := {ω : ℕ → ℤ | ω 0 = -(e : ℤ) - j})
      ((measurable_pi_apply 0) (measurableSet_singleton _))
    rw [this, measure_coord_eq]
  · intro a b hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    have : walkSum t' ω = a := h1.1.2
    have : walkSum t' ω = b := h2.1.2
    omega
  · exact fun e => (measurableSet_greenEvent e t').inter
      ((measurable_pi_apply t') (measurableSet_singleton _))

theorem measure_ladderHeight_one_eq [SkipFreeStepLaw p] {j : ℕ} (hj : 1 ≤ j) :
    iidLaw p {ω | ladderHeight 1 ω = j} = greenFun p 0 * p (Set.Iic (-(j : ℤ))) := by
  have hset : {ω | ladderHeight 1 ω = j} =
      ⋃ t' : ℕ, {ω | negTime ω = (t' + 1 : ℕ) ∧ walkSum (t' + 1) ω = -(j : ℤ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      unfold ladderHeight at h
      rw [ladderTime_one] at h
      by_cases ht : negTime ω = ⊤
      · rw [ht] at h; simp at h; omega
      · obtain ⟨t, ht'⟩ := ENat.ne_top_iff_exists.1 ht
        rw [← ht', ENat.toNat_natCast] at h
        have hneg := walkSum_negTime_lt ht'.symm
        have : t ≠ 0 := by rintro rfl; simp at hneg
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero this
        exact ⟨t', ht'.symm, by omega⟩
    · rintro ⟨t', h1, h2⟩
      unfold ladderHeight
      rw [ladderTime_one, h1, ENat.toNat_natCast, h2]; simp
  have hmeas : ∀ t' : ℕ, MeasurableSet
      {ω : ℕ → ℤ | negTime ω = (t' + 1 : ℕ) ∧ walkSum (t' + 1) ω = -(j : ℤ)} := by
    intro t'
    have : {ω : ℕ → ℤ | negTime ω = (t' + 1 : ℕ) ∧ walkSum (t' + 1) ω = -(j : ℤ)} =
        {ω | negTime ω = (t' + 1 : ℕ)} ∩ {ω | walkSum (t' + 1) ω = -(j : ℤ)} := rfl
    rw [this]
    exact (isCoordStoppingTime_negTime.measurableSet_eq (t' + 1)).inter
      (measurableSet_eq_fun (measurable_walkSum _) measurable_const)
  rw [hset, measure_iUnion]
  · simp_rw [measure_negTime_eq _ hj]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_right]
    have hg : ∀ e : ℕ, ∑' t', iidLaw p (greenEvent e t') = greenFun p 0 := fun e => greenFun_const e
    simp_rw [hg]
    rw [ENNReal.tsum_mul_left, p_Iic_eq_tsum]
    congr 1
    refine tsum_congr fun e => ?_
    congr 1
    ext x
    simp only [Set.mem_singleton_iff]
    constructor <;> intro h <;> omega
  · intro a b hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    have h3 := h1.1.symm.trans h2.1
    have : a + 1 = b + 1 := by exact_mod_cast h3
    omega
  · exact hmeas


/-! ### Moments of the step law -/

/-- `a⁻ = max (-a) 0` as a natural number. -/
def stepNegPart (a : ℤ) : ℕ := (-a).toNat

section StepMoments

variable [h : SkipFreeStepLaw p]

theorem ae_toNat_eq : ∀ᵐ a ∂p, ((a.toNat : ℕ) : ℝ) = ({1} : Set ℤ).indicator (fun _ => (1 : ℝ)) a := by
  filter_upwards [h.ae_le_one] with a ha
  by_cases h1 : a = 1
  · subst h1; simp
  · have : a ≤ 0 := by omega
    have : a.toNat = 0 := by omega
    simp [this, h1]

theorem stepNegPart_le_abs (a : ℤ) : ((stepNegPart a : ℕ) : ℝ) ≤ |(a : ℝ)| := by
  rcases le_or_gt a 0 with h0 | h0
  · have : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have h2 : ((((-a).toNat : ℕ) : ℤ) : ℝ) = ((-a : ℤ) : ℝ) := by rw [this]
    push_cast at h2
    unfold stepNegPart
    rw [h2]; exact neg_le_abs _
  · have : (-a).toNat = 0 := by omega
    unfold stepNegPart
    rw [this]; simp

theorem integrable_stepNegPart : Integrable (fun a : ℤ => ((stepNegPart a : ℕ) : ℝ)) p := by
  refine SkipFreeStepLaw.integrable_id.norm.mono' (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact stepNegPart_le_abs a

theorem integrable_stepNegPart_sq : Integrable (fun a : ℤ => ((stepNegPart a : ℕ) : ℝ) ^ 2) p := by
  refine h.integrable_sq.mono' (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast]
  have := stepNegPart_le_abs a
  rw [← sq_abs (a : ℝ)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2

theorem integrable_toNat : Integrable (fun a : ℤ => ((a.toNat : ℕ) : ℝ)) p := by
  have : Integrable (fun a : ℤ => ({1} : Set ℤ).indicator (fun _ => (1 : ℝ)) a) p :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)
  exact this.congr (by filter_upwards [ae_toNat_eq (p := p)] with a ha; exact ha.symm)

theorem integral_toNat : ∫ a : ℤ, ((a.toNat : ℕ) : ℝ) ∂p = upProb p := by
  rw [integral_congr_ae ae_toNat_eq]
  exact SkipFreeStepLaw.integral_indicator_one

theorem integral_stepNegPart : ∫ a : ℤ, ((stepNegPart a : ℕ) : ℝ) ∂p = upProb p := by
  have e : ∀ a : ℤ, ((stepNegPart a : ℕ) : ℝ) = ((a.toNat : ℕ) : ℝ) - (a : ℝ) := by
    intro a
    have := Int.toNat_sub_toNat_neg a
    unfold stepNegPart
    have h2 : (((a.toNat : ℕ) : ℤ) : ℝ) - ((((-a).toNat : ℕ) : ℤ) : ℝ) = (a : ℝ) := by
      rw [← Int.cast_sub, this]
    push_cast at h2
    linarith
  simp_rw [e]
  rw [integral_sub integrable_toNat SkipFreeStepLaw.integrable_id, integral_toNat, h.integral_id]
  simp

theorem integral_stepNegPart_sq : ∫ a : ℤ, ((stepNegPart a : ℕ) : ℝ) ^ 2 ∂p = stepVar p - upProb p := by
  have e : ∀ a : ℤ, ((stepNegPart a : ℕ) : ℝ) ^ 2 = (a : ℝ) ^ 2 - ((a.toNat : ℕ) : ℝ) ^ 2 := by
    intro a
    rcases le_or_gt a 0 with h0 | h0
    · have : a.toNat = 0 := by omega
      have h2 : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have h3 : ((((-a).toNat : ℕ) : ℤ) : ℝ) = ((-a : ℤ) : ℝ) := by rw [h2]
      push_cast at h3
      unfold stepNegPart
      rw [this, h3]; simp
    · have : (-a).toNat = 0 := by omega
      have h2 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have h3 : (((a.toNat : ℕ) : ℤ) : ℝ) = (a : ℝ) := by rw [h2]
      push_cast at h3
      unfold stepNegPart
      rw [this, h3]; simp
  have hq : ∀ᵐ a ∂p, ((a.toNat : ℕ) : ℝ) ^ 2 = ({1} : Set ℤ).indicator (fun _ => (1 : ℝ)) a := by
    filter_upwards [ae_toNat_eq (p := p)] with a ha
    rw [ha]
    by_cases h1 : a = 1 <;> simp [h1]
  simp_rw [e]
  rw [integral_sub h.integrable_sq, integral_congr_ae hq, SkipFreeStepLaw.integral_indicator_one]
  · rfl
  · exact ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)).congr
      (by filter_upwards [hq] with a ha; exact ha.symm)

end StepMoments


/-! ### The tail sums of the step law -/

/-- `r(j) = p{a ≤ -j}`. -/
def stepTail (p : Measure ℤ) (j : ℕ) : ℝ≥0∞ := p (Set.Iic (-(j : ℤ)))

theorem tsum_indicator_Iic (c : ℕ → ℝ≥0∞) (a : ℤ) :
    ∑' j : ℕ, (Set.Iic (-((j + 1 : ℕ) : ℤ))).indicator (fun _ => c j) a =
      ∑ j ∈ Finset.range (stepNegPart a), c j := by
  rw [tsum_eq_sum (s := Finset.range (stepNegPart a))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Set.indicator_of_mem]
    simp only [Set.mem_Iic, Finset.mem_range, stepNegPart] at hj ⊢
    omega
  · intro j hj
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_Iic, Finset.mem_range, stepNegPart, not_lt] at hj ⊢
    omega

theorem tsum_stepTail_weighted [IsProbabilityMeasure p] (c : ℕ → ℝ≥0∞) :
    ∑' j : ℕ, c j * stepTail p (j + 1) = ∫⁻ a, ∑ j ∈ Finset.range (stepNegPart a), c j ∂p := by
  have : ∀ j : ℕ, c j * stepTail p (j + 1) =
      ∫⁻ a, (Set.Iic (-((j + 1 : ℕ) : ℤ))).indicator (fun _ => c j) a ∂p := by
    intro j
    rw [lintegral_indicator_const measurableSet_Iic]
    rfl
  simp_rw [this]
  rw [← lintegral_tsum fun j => (measurable_const.indicator measurableSet_Iic).aemeasurable]
  exact lintegral_congr fun a => tsum_indicator_Iic c a

theorem lintegral_stepNegPart [SkipFreeStepLaw p] : ∫⁻ a, ((stepNegPart a : ℕ) : ℝ≥0∞) ∂p = p {1} := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (μ := p) integrable_stepNegPart
    (Filter.Eventually.of_forall fun a => Nat.cast_nonneg _)
  rw [integral_stepNegPart] at h1
  simp only [ENNReal.ofReal_natCast] at h1
  rw [← h1]
  unfold upProb
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem tsum_stepTail [SkipFreeStepLaw p] : ∑' j : ℕ, stepTail p (j + 1) = p {1} := by
  have := tsum_stepTail_weighted (p := p) (fun _ => 1)
  simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  rw [this, lintegral_stepNegPart]

theorem tsum_weighted_stepTail [SkipFreeStepLaw p] :
    ∑' j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) * stepTail p (j + 1) = ENNReal.ofReal (stepVar p / 2) := by
  have := tsum_stepTail_weighted (p := p) (fun j => ((j + 1 : ℕ) : ℝ≥0∞))
  rw [this]
  have e : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (((m : ℝ) ^ 2 + (m : ℝ)) / 2) := by
    intro m
    have : ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) = ((m : ℝ) ^ 2 + (m : ℝ)) / 2 := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [← this, ENNReal.ofReal_sum_of_nonneg (fun j _ => Nat.cast_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (ENNReal.ofReal_natCast _).symm
  simp_rw [e]
  have hint : Integrable (fun a : ℤ => (((stepNegPart a : ℕ) : ℝ) ^ 2 + ((stepNegPart a : ℕ) : ℝ)) / 2) p :=
    (integrable_stepNegPart_sq.add integrable_stepNegPart).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun a => by positivity)]
  congr 1
  rw [integral_div, integral_add integrable_stepNegPart_sq integrable_stepNegPart, integral_stepNegPart,
    integral_stepNegPart_sq]
  ring


theorem measurable_ladderHeight (k : ℕ) : Measurable (ladderHeight k) := by
  have hg := measurable_toNat_stopping (isCoordStoppingTime_ladderTime k)
  have : (ladderHeight k) = (fun q : ℕ × (ℕ → ℤ) => -walkSum q.1 q.2) ∘
      (fun ω => ((ladderTime k ω).toNat, ω)) := rfl
  rw [this]
  refine Measurable.comp ?_ (hg.prodMk measurable_id)
  exact measurable_from_prod_countable_right fun n => (measurable_walkSum n).neg

/-! ### F4: the Green function and the law of `H_1` -/

theorem tsum_measure_ladderHeight_one [SkipFreeStepLaw p] :
    ∑' j : ℕ, iidLaw p {ω | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)} = 1 := by
  have hset : (⋃ j : ℕ, {ω : ℕ → ℤ | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)}) =
      {ω | negTime ω ≠ ⊤} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj⟩ ht
      unfold ladderHeight at hj
      rw [ladderTime_one, ht] at hj
      simp at hj
      omega
    · intro ht
      have := one_le_ladderHeight_one ht
      exact ⟨(ladderHeight 1 ω - 1).toNat, by omega⟩
  have hmeas : ∀ j : ℕ, MeasurableSet {ω : ℕ → ℤ | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)} := by
    intro j
    exact measurableSet_eq_fun (measurable_ladderHeight 1) measurable_const
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ =>
      {ω : ℕ → ℤ | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)}) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    have : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := h1.symm.trans h2
    omega
  rw [← measure_iUnion hdisj hmeas, hset]
  have := ae_negTime_ne_top (p := p)
  rw [ae_iff] at this
  have h2 : iidLaw p {ω | negTime ω ≠ ⊤} = 1 := by
    have hm : MeasurableSet {ω : ℕ → ℤ | negTime ω ≠ ⊤} :=
      isCoordStoppingTime_negTime.measurableSet_top.compl
    refine (prob_compl_eq_zero_iff (μ := iidLaw p) hm).1 ?_
    rw [← this]; congr 1
  exact h2


theorem greenFun_zero_mul [SkipFreeStepLaw p] : greenFun p 0 * p {1} = 1 := by
  rw [← tsum_measure_ladderHeight_one (p := p), ← tsum_stepTail (p := p), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [measure_ladderHeight_one_eq (by omega)]
  rfl

theorem greenFun_eq_inv [SkipFreeStepLaw p] (e : ℕ) : greenFun p e = (p {1})⁻¹ := by
  rw [greenFun_const]
  exact ENNReal.eq_inv_of_mul_eq_one_left greenFun_zero_mul

theorem measure_ladderHeight_one_eq_div [SkipFreeStepLaw p] {j : ℕ} (hj : 1 ≤ j) :
    iidLaw p {ω | ladderHeight 1 ω = j} = p (Set.Iic (-(j : ℤ))) / p {1} := by
  rw [measure_ladderHeight_one_eq hj, greenFun_eq_inv, ENNReal.div_eq_inv_mul]

/-- `h(j) = P[H_1 = j]`. -/
def ladderLaw (p : Measure ℤ) (j : ℕ) : ℝ := (iidLaw p).real {ω | ladderHeight 1 ω = j}

theorem ladderLaw_zero [SkipFreeStepLaw p] : ladderLaw p 0 = 0 := by
  unfold ladderLaw
  rw [measureReal_eq_zero_iff]
  have := ae_negTime_ne_top (p := p)
  rw [ae_iff] at this
  refine measure_mono_null (fun ω hω => ?_) this
  simp only [Set.mem_ofPred_eq, Nat.cast_zero] at hω ⊢
  intro ht
  have := one_le_ladderHeight_one ht
  omega

theorem ladderLaw_eq [SkipFreeStepLaw p] {j : ℕ} (hj : 1 ≤ j) :
    ladderLaw p j = p.real (Set.Iic (-(j : ℤ))) / upProb p := by
  unfold ladderLaw
  simp only [Measure.real]
  rw [measure_ladderHeight_one_eq_div hj, ENNReal.toReal_div]
  rfl

theorem ladderLaw_nonneg (j : ℕ) : 0 ≤ ladderLaw p j := measureReal_nonneg

theorem hasSum_ladderLaw [SkipFreeStepLaw p] : HasSum (ladderLaw p) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, ladderLaw_zero, sub_zero]
  have hne : ∑' j : ℕ, iidLaw p {ω | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)} ≠ ⊤ := by
    rw [tsum_measure_ladderHeight_one]; exact ENNReal.one_ne_top
  have := ENNReal.hasSum_toReal hne
  have h2 : ∑' j : ℕ, ((iidLaw p) {ω | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)}).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), tsum_measure_ladderHeight_one]
    simp
  rw [h2] at this
  simpa [ladderLaw, Measure.real] using this


theorem greenFun_toReal [SkipFreeStepLaw p] (e : ℕ) : (greenFun p e).toReal = 1 / upProb p := by
  rw [greenFun_eq_inv, ENNReal.toReal_inv]
  simp [upProb]

theorem hasSum_mul_ladderLaw [SkipFreeStepLaw p] :
    HasSum (fun j : ℕ => (j : ℝ) * ladderLaw p j) (stepVar p / (2 * upProb p)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have e1 : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) * iidLaw p {ω | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)} =
      greenFun p 0 * (((j + 1 : ℕ) : ℝ≥0∞) * stepTail p (j + 1)) := by
    intro j
    rw [measure_ladderHeight_one_eq (by omega)]
    unfold stepTail
    ring
  have e2 : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) * iidLaw p {ω | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)} =
      ENNReal.ofReal (stepVar p / (2 * upProb p)) := by
    simp_rw [e1]
    rw [ENNReal.tsum_mul_left, tsum_weighted_stepTail, greenFun_eq_inv]
    have hν : 0 < upProb p := SkipFreeStepLaw.upProb_pos
    have h1 : p {1} = ENNReal.ofReal (upProb p) := by
      unfold upProb; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [h1, ← ENNReal.ofReal_inv_of_pos hν, ← ENNReal.ofReal_mul (inv_nonneg.2 hν.le)]
    congr 1
    field_simp
  have hne : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) *
      iidLaw p {ω | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)} ≠ ⊤ := by
    rw [e2]; exact ENNReal.ofReal_ne_top
  have := ENNReal.hasSum_toReal hne
  have h3 : ∑' j : ℕ, (((j + 1 : ℕ) : ℝ≥0∞) *
      iidLaw p {ω | ladderHeight 1 ω = ((j + 1 : ℕ) : ℤ)}).toReal = stepVar p / (2 * upProb p) := by
    rw [← ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (measure_ne_top _ _)), e2, ENNReal.toReal_ofReal (div_nonneg SkipFreeStepLaw.stepVar_pos.le
    (by have := SkipFreeStepLaw.upProb_pos (p := p); positivity))]
  rw [h3] at this
  convert this using 2 with j
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl

end BipolarBusemann.Infrastructure.Walk.Fluct
