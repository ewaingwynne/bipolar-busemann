/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
Vendored from the author's directed-distance-ust project (file Infrastructure/Walk, commit 49cf5c9);
only the namespace and module paths were changed. See PROVENANCE.md.
-/
module

public import BipolarBusemann.Infrastructure.Walk.IIDShift
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Data.ENat.Basic

/-!
# The strong Markov property for i.i.d. sequences and i.i.d. blocks between iterated stopping times

For `P = Measure.infinitePi (fun _ => ν)` on `ℕ → α` and an `ℕ∞`-valued stopping time `τ` of the natural
filtration (`{τ = n}` depends only on the coordinates `< n`, `IsCoordStoppingTime`), we prove:

* `strongMarkov_inter`: `P(A ∩ {τ < ∞} ∩ θ_τ⁻¹ B) = P(A ∩ {τ < ∞}) · P(B)` for `A` determined by the
  coordinates `< n` on `{τ = n}`;
* the iterated times `τ_0 = 0`, `τ_{k+1} = τ_k + τ ∘ θ_{τ_k}` (`iterTime`) are stopping times;
* if `τ < ∞` almost surely, the blocks `block τ k` (the list `(ω (τ_k + i))_{i < τ_{k+1} - τ_k}`) are
  i.i.d. (`iIndepFun_block`, `identDistrib_block`).

The statements are for countable `α` with measurable singletons.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk

/-- The discrete measurable space structure on lists, used for the blocks `block τ k`. -/
instance instMeasurableSpaceList {β : Type*} : MeasurableSpace (List β) := ⊤

section Basic

variable {α : Type*} [MeasurableSpace α]

/-- The i.i.d. law on `ℕ → α` with marginal `ν`. -/
abbrev iidLaw (ν : Measure α) : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => ν

/-- An `ℕ∞`-valued stopping time of the natural filtration of a sequence: `{τ = n}` depends only on
the coordinates `< n`. -/
def IsCoordStoppingTime (τ : (ℕ → α) → ℕ∞) : Prop := ∀ n : ℕ, DepsBelow n {ω | τ ω = n}

theorem DepsBelow.measurableSet [Countable α] [MeasurableSingletonClass α] [Nonempty α] {m : ℕ}
    {A : Set (ℕ → α)} (hA : DepsBelow m A) : MeasurableSet A := by
  rw [hA.eq_preimage (Classical.arbitrary α)]
  have hf : MeasurableSet (extendPrefix (Classical.arbitrary α) m ⁻¹' A) :=
    (Set.to_countable _).measurableSet
  exact (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ) : Measurable (prefixFn (α := α) m)) hf

variable [Countable α] [MeasurableSingletonClass α] [Nonempty α]

theorem IsCoordStoppingTime.measurableSet_eq {τ : (ℕ → α) → ℕ∞}
    (hτ : IsCoordStoppingTime τ) (n : ℕ) :
    MeasurableSet {ω | τ ω = n} := (hτ n).measurableSet

theorem IsCoordStoppingTime.measurableSet_top {τ : (ℕ → α) → ℕ∞} (hτ : IsCoordStoppingTime τ) :
    MeasurableSet {ω | τ ω = ⊤} := by
  have : {ω | τ ω = ⊤} = (⋃ n : ℕ, {ω | τ ω = n})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro h n hn; rw [h] at hn; exact ENat.top_ne_natCast n hn
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
      exact h n hn.symm
  rw [this]
  exact (MeasurableSet.iUnion hτ.measurableSet_eq).compl

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem inter_ne_top_eq_iUnion (τ : (ℕ → α) → ℕ∞) (A : Set (ℕ → α)) :
    A ∩ {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, A ∩ {ω | τ ω = n} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hA, h⟩
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    exact ⟨n, hA, hn.symm⟩
  · rintro ⟨n, hA, h⟩
    exact ⟨hA, by rw [h]; exact ENat.natCast_ne_top n⟩

/-- **Strong Markov property** for i.i.d. sequences: for a stopping time `τ`, an event `A` determined by
the coordinates `< n` on `{τ = n}` and a measurable `B`, the shifted sequence `θ_τ ω` is independent
of `A` on `{τ < ∞}`, with law `P`. -/
theorem strongMarkov_inter (ν : Measure α) [IsProbabilityMeasure ν] {τ : (ℕ → α) → ℕ∞}
    {A B : Set (ℕ → α)}
    (hA : ∀ n : ℕ, DepsBelow n (A ∩ {ω | τ ω = n})) (hB : MeasurableSet B) :
    iidLaw ν (A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B}) =
      iidLaw ν (A ∩ {ω | τ ω ≠ ⊤}) * iidLaw ν B := by
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => A ∩ {ω | τ ω = n}) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
    have := h1.2.symm.trans h2.2
    exact_mod_cast this
  have h1 : A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B} =
      ⋃ n : ℕ, (A ∩ {ω | τ ω = n}) ∩ shiftN n ⁻¹' B := by
    rw [inter_ne_top_eq_iUnion, Set.iUnion_inter]
    refine Set.iUnion_congr fun n => ?_
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hA', h⟩, hB'⟩
      rw [h] at hB'
      exact ⟨⟨hA', h⟩, by simpa using hB'⟩
    · rintro ⟨⟨hA', h⟩, hB'⟩
      refine ⟨⟨hA', h⟩, ?_⟩
      rw [h]; simpa using hB'
  rw [h1, inter_ne_top_eq_iUnion, measure_iUnion, measure_iUnion hdisj
    (fun n => (hA n).measurableSet), ← ENNReal.tsum_mul_right]
  · refine tsum_congr fun n => ?_
    exact prob_inter_shiftN ν (hA n) (hA n).measurableSet (Classical.arbitrary α) hB
  · intro i j hij
    exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  · exact fun n => ((hA n).measurableSet).inter ((measurable_shiftN n) hB)

/-- The iterated stopping times `τ_0 = 0`, `τ_{k+1} = τ_k + τ ∘ θ_{τ_k}` (with `⊤ + x = ⊤`). -/
def iterTime (τ : (ℕ → α) → ℕ∞) : ℕ → (ℕ → α) → ℕ∞
  | 0, _ => 0
  | k + 1, ω => iterTime τ k ω + τ (shiftN (iterTime τ k ω).toNat ω)

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem iterTime_zero (τ : (ℕ → α) → ℕ∞) (ω : ℕ → α) : iterTime τ 0 ω = 0 := rfl

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem iterTime_succ (τ : (ℕ → α) → ℕ∞) (k : ℕ) (ω : ℕ → α) :
    iterTime τ (k + 1) ω = iterTime τ k ω + τ (shiftN (iterTime τ k ω).toNat ω) := rfl

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem iterTime_mono (τ : (ℕ → α) → ℕ∞) (ω : ℕ → α) : Monotone fun k => iterTime τ k ω :=
  monotone_nat_of_le_succ fun k => by
    rw [iterTime_succ]; exact le_self_add

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem iterTime_one (τ : (ℕ → α) → ℕ∞) (ω : ℕ → α) : iterTime τ 1 ω = τ ω := by
  have : shiftN 0 ω = ω := by funext i; simp [shiftN]
  simp [iterTime_succ, iterTime_zero, this]

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
/-- If two sequences agree below `n` and `τ_k = m ≤ n` for one of them, the same holds for the other. -/
theorem iterTime_eq_of_agree {τ : (ℕ → α) → ℕ∞} (hτ : IsCoordStoppingTime τ) (k : ℕ) :
    ∀ (n : ℕ) (ω ω' : ℕ → α), (∀ i < n, ω i = ω' i) → ∀ m : ℕ, iterTime τ k ω = m → m ≤ n →
      iterTime τ k ω' = m := by
  induction k with
  | zero => intro n ω ω' _ m hm _; simpa [iterTime_zero] using hm
  | succ k ih =>
    intro n ω ω' h m hm hmn
    rw [iterTime_succ] at hm
    have hne : iterTime τ k ω ≠ ⊤ := by
      intro ht; rw [ht] at hm; simp at hm
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hne
    have hne2 : τ (shiftN (iterTime τ k ω).toNat ω) ≠ ⊤ := by
      intro ht; rw [ht] at hm; simp at hm
    rw [← ha, ENat.toNat_natCast] at hm hne2
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hne2
    rw [← hb] at hm
    have hab : a + b = m := by exact_mod_cast hm
    have hk' := ih a ω ω' (fun i hi => h i (by omega)) a ha.symm le_rfl
    have hsh := hτ b (shiftN a ω) (shiftN a ω') (fun i hi => h (a + i) (by omega))
    have h2 : τ (shiftN a ω') = b := hsh.1 hb.symm
    rw [iterTime_succ, hk', ENat.toNat_natCast, h2, ← hab]
    simp

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem IsCoordStoppingTime.iterTime {τ : (ℕ → α) → ℕ∞} (hτ : IsCoordStoppingTime τ) (k : ℕ) :
    IsCoordStoppingTime (iterTime τ k) := by
  intro n ω ω' h
  constructor
  · intro hω; exact iterTime_eq_of_agree hτ k n ω ω' h n hω le_rfl
  · intro hω'; exact iterTime_eq_of_agree hτ k n ω' ω (fun i hi => (h i hi).symm) n hω' le_rfl

/-- The `k`-th block `(ω (τ_k + i))_{i < τ_{k+1} - τ_k}` (empty if `τ_{k+1} = ⊤`). -/
def block (τ : (ℕ → α) → ℕ∞) (k : ℕ) (ω : ℕ → α) : List α :=
  (List.range (iterTime τ (k + 1) ω - iterTime τ k ω).toNat).map
    fun i => ω ((iterTime τ k ω).toNat + i)

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem block_eq_of_agree {τ : (ℕ → α) → ℕ∞} (hτ : IsCoordStoppingTime τ) {k n : ℕ} {ω ω' : ℕ → α}
    (h : ∀ i < n, ω i = ω' i) (hle : iterTime τ (k + 1) ω ≤ n) :
    block τ k ω' = block τ k ω := by
  have h1 : iterTime τ (k + 1) ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
  have h0 : iterTime τ k ω ≠ ⊤ :=
    ne_top_of_le_ne_top h1 (iterTime_mono τ ω (Nat.le_succ k))
  obtain ⟨m1, hm1⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨m0, hm0⟩ := ENat.ne_top_iff_exists.1 h0
  have hm1n : m1 ≤ n := by rw [← hm1] at hle; exact_mod_cast hle
  have hm01 : m0 ≤ m1 := by
    have this : iterTime τ k ω ≤ iterTime τ (k + 1) ω := iterTime_mono τ ω (Nat.le_succ k)
    rw [← hm1, ← hm0] at this; exact_mod_cast this
  have e1 := iterTime_eq_of_agree hτ (k + 1) n ω ω' h m1 hm1.symm hm1n
  have e0 := iterTime_eq_of_agree hτ k n ω ω' h m0 hm0.symm (by omega)
  unfold block
  rw [e1, e0, ← hm1, ← hm0]
  have : ((m1 : ℕ∞) - (m0 : ℕ∞)).toNat = m1 - m0 := by
    rw [← ENat.natCast_sub, ENat.toNat_natCast]
  rw [this]
  simp only [ENat.toNat_natCast]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  exact (h (m0 + i) (by omega)).symm

theorem enat_natCast_add_sub_cancel_left (n : ℕ) (u : ℕ∞) : (n : ℕ∞) + u - n = u :=
  (ENat.addLECancellable_of_ne_top (ENat.natCast_ne_top n)).add_tsub_cancel_left

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem block_eq_nil_of_top {τ : (ℕ → α) → ℕ∞} {k : ℕ} {ω : ℕ → α}
    (h : iterTime τ (k + 1) ω = ⊤) : block τ k ω = [] := by
  unfold block
  rw [h]
  generalize iterTime τ k ω = t
  induction t using ENat.recTopCoe <;> simp

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem block_eq_block_zero_shift {τ : (ℕ → α) → ℕ∞} {k n : ℕ} {ω : ℕ → α}
    (h : iterTime τ k ω = n) : block τ k ω = block τ 0 (shiftN n ω) := by
  unfold block
  rw [iterTime_succ τ k ω, h, iterTime_one, iterTime_zero]
  simp only [ENat.toNat_natCast, tsub_zero]
  rw [enat_natCast_add_sub_cancel_left n]
  simp [shiftN]

theorem measurableSet_block_preimage {τ : (ℕ → α) → ℕ∞} (hτ : IsCoordStoppingTime τ) (k : ℕ)
    (C : Set (List α)) : MeasurableSet (block τ k ⁻¹' C) := by
  have hk := hτ.iterTime (k + 1)
  have e : block τ k ⁻¹' C = (⋃ m : ℕ, (block τ k ⁻¹' C ∩ {ω | iterTime τ (k + 1) ω = m})) ∪
      {ω | iterTime τ (k + 1) ω = ⊤ ∧ ([] : List α) ∈ C} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hω
      by_cases ht : iterTime τ (k + 1) ω = ⊤
      · right; refine ⟨ht, ?_⟩; rw [block_eq_nil_of_top ht] at hω; exact hω
      · left; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 ht; exact ⟨m, hω, hm.symm⟩
    · rintro (⟨m, hω, _⟩ | ⟨ht, hC⟩)
      · exact hω
      · rw [block_eq_nil_of_top ht]; exact hC
  rw [e]
  refine MeasurableSet.union (MeasurableSet.iUnion fun m => ?_) ?_
  · have : DepsBelow m (block τ k ⁻¹' C ∩ {ω | iterTime τ (k + 1) ω = m}) := by
      have one : ∀ ω ω' : ℕ → α, (∀ i < m, ω i = ω' i) →
          ω ∈ block τ k ⁻¹' C ∩ {ω | iterTime τ (k + 1) ω = m} →
          ω' ∈ block τ k ⁻¹' C ∩ {ω | iterTime τ (k + 1) ω = m} := by
        rintro ω ω' h ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · simp only [Set.mem_preimage] at h1 ⊢
          rwa [block_eq_of_agree hτ h (le_of_eq h2)]
        · exact iterTime_eq_of_agree hτ (k + 1) m ω ω' h m h2 le_rfl
      exact fun ω ω' h => ⟨one ω ω' h, one ω' ω fun i hi => (h i hi).symm⟩
    exact this.measurableSet
  · by_cases hC : ([] : List α) ∈ C
    · simpa [hC] using hk.measurableSet_top
    · simp [hC]

/-- If `τ < ∞` a.s., then every `τ_k < ∞` a.s. -/
theorem ae_iterTime_ne_top (ν : Measure α) [IsProbabilityMeasure ν] {τ : (ℕ → α) → ℕ∞}
    (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ω ∂iidLaw ν, τ ω ≠ ⊤) (k : ℕ) :
    ∀ᵐ ω ∂iidLaw ν, iterTime τ k ω ≠ ⊤ := by
  induction k with
  | zero => exact Filter.Eventually.of_forall fun ω => by simp [iterTime_zero]
  | succ k ih =>
    have hB : MeasurableSet {ω : ℕ → α | τ ω = ⊤} := hτ.measurableSet_top
    have hPB : iidLaw ν {ω : ℕ → α | τ ω = ⊤} = 0 := by simpa using ae_iff.1 hfin
    have hSM := strongMarkov_inter ν (τ := iterTime τ k) (A := Set.univ)
      (fun n => by simpa using (hτ.iterTime k) n) hB
    rw [hPB, mul_zero] at hSM
    filter_upwards [ih, measure_eq_zero_iff_ae_notMem.1 hSM] with ω h1 h2
    rw [iterTime_succ]
    rw [Ne, ENat.add_eq_top, not_or]
    refine ⟨h1, fun ht => h2 ⟨⟨trivial, h1⟩, ht⟩⟩

theorem measure_inter_block (ν : Measure α) [IsProbabilityMeasure ν] {τ : (ℕ → α) → ℕ∞}
    (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ω ∂iidLaw ν, τ ω ≠ ⊤) (k : ℕ) {A : Set (ℕ → α)}
    (hA : ∀ n : ℕ, DepsBelow n (A ∩ {ω | iterTime τ k ω = n})) (C : Set (List α)) :
    iidLaw ν (A ∩ block τ k ⁻¹' C) = iidLaw ν A * iidLaw ν (block τ 0 ⁻¹' C) := by
  have hB : MeasurableSet (block τ 0 ⁻¹' C) := measurableSet_block_preimage hτ 0 C
  have hSM := strongMarkov_inter ν (τ := iterTime τ k) hA hB
  have hnull : iidLaw ν {ω | iterTime τ k ω ≠ ⊤}ᶜ = 0 := by
    exact ae_iff.1 (ae_iterTime_ne_top ν hτ hfin k)
  have e1 : A ∩ {ω | iterTime τ k ω ≠ ⊤} ∩ {ω | shiftN (iterTime τ k ω).toNat ω ∈ block τ 0 ⁻¹' C} =
      (A ∩ block τ k ⁻¹' C) ∩ {ω | iterTime τ k ω ≠ ⊤} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hA', ht⟩, hb⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
      rw [block_eq_block_zero_shift hn.symm]
      rw [← hn, ENat.toNat_natCast] at hb
      exact ⟨⟨hA', hb⟩, ht⟩
    · rintro ⟨⟨hA', hb⟩, ht⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
      rw [block_eq_block_zero_shift hn.symm] at hb
      refine ⟨⟨hA', ht⟩, ?_⟩
      rw [← hn, ENat.toNat_natCast]; exact hb
  rw [e1, measure_inter_conull hnull, measure_inter_conull hnull] at hSM
  exact hSM

/-- The event that the first `k` blocks lie in the prescribed sets. -/
def blocksEvent (τ : (ℕ → α) → ℕ∞) (k : ℕ) (B : ℕ → Set (List α)) : Set (ℕ → α) :=
  ⋂ j ∈ Finset.range k, block τ j ⁻¹' B j

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem depsBelow_blocksEvent {τ : (ℕ → α) → ℕ∞} (hτ : IsCoordStoppingTime τ) (k : ℕ)
    (B : ℕ → Set (List α)) (n : ℕ) :
    DepsBelow n (blocksEvent τ k B ∩ {ω | iterTime τ k ω = n}) := by
  have one : ∀ ω ω' : ℕ → α, (∀ i < n, ω i = ω' i) →
      ω ∈ blocksEvent τ k B ∩ {ω | iterTime τ k ω = n} →
      ω' ∈ blocksEvent τ k B ∩ {ω | iterTime τ k ω = n} := by
    rintro ω ω' h ⟨h1, h2⟩
    refine ⟨?_, iterTime_eq_of_agree hτ k n ω ω' h n h2 le_rfl⟩
    simp only [blocksEvent, Set.mem_iInter, Finset.mem_range, Set.mem_preimage] at h1 ⊢
    intro j hj
    rw [block_eq_of_agree hτ h]
    · exact h1 j hj
    · calc iterTime τ (j + 1) ω ≤ iterTime τ k ω := iterTime_mono τ ω hj
        _ = n := h2
        _ ≤ n := le_rfl
  exact fun ω ω' h => ⟨one ω ω' h, one ω' ω fun i hi => (h i hi).symm⟩

theorem measure_block_preimage_eq (ν : Measure α) [IsProbabilityMeasure ν] {τ : (ℕ → α) → ℕ∞}
    (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ω ∂iidLaw ν, τ ω ≠ ⊤) (k : ℕ) (C : Set (List α)) :
    iidLaw ν (block τ k ⁻¹' C) = iidLaw ν (block τ 0 ⁻¹' C) := by
  have := measure_inter_block ν hτ hfin k (A := Set.univ)
    (fun n => by simpa using (hτ.iterTime k) n) C
  simpa using this

theorem measure_blocksEvent (ν : Measure α) [IsProbabilityMeasure ν] {τ : (ℕ → α) → ℕ∞}
    (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ω ∂iidLaw ν, τ ω ≠ ⊤) (B : ℕ → Set (List α)) (k : ℕ) :
    iidLaw ν (blocksEvent τ k B) = ∏ j ∈ Finset.range k, iidLaw ν (block τ 0 ⁻¹' B j) := by
  induction k with
  | zero => simp [blocksEvent]
  | succ k ih =>
    have e : blocksEvent τ (k + 1) B = blocksEvent τ k B ∩ block τ k ⁻¹' B k := by
      ext ω
      simp only [blocksEvent, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff,
        Set.mem_preimage]
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h1 j hj
        · exact h2
    rw [e, measure_inter_block ν hτ hfin k (depsBelow_blocksEvent hτ k B) (B k), ih,
      Finset.prod_range_succ]

/-- The blocks between the iterated stopping times of an a.s. finite stopping time are independent. -/
theorem iIndepFun_block (ν : Measure α) [IsProbabilityMeasure ν] {τ : (ℕ → α) → ℕ∞}
    (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ω ∂iidLaw ν, τ ω ≠ ⊤) :
    iIndepFun (fun k => block τ k) (iidLaw ν) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  set k := S.sup id + 1 with hk
  have hSk : ∀ i ∈ S, i < k := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  set B : ℕ → Set (List α) := fun j => if j ∈ S then sets j else Set.univ with hB
  have e : ⋂ i ∈ S, block τ i ⁻¹' sets i = blocksEvent τ k B := by
    ext ω
    simp only [blocksEvent, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
    constructor
    · intro h j hj
      by_cases hjS : j ∈ S
      · simp only [hB, hjS, ite_true]; exact h j hjS
      · simp [hB, hjS]
    · intro h i hi
      have := h i (hSk i hi)
      simpa [hB, hi] using this
  rw [e, measure_blocksEvent ν hτ hfin]
  have hsub : S ⊆ Finset.range k := fun i hi => Finset.mem_range.2 (hSk i hi)
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [measure_block_preimage_eq ν hτ hfin i]
    simp [hB, hi]
  · intro j _ hj
    simp [hB, hj]

theorem identDistrib_block (ν : Measure α) [IsProbabilityMeasure ν] {τ : (ℕ → α) → ℕ∞}
    (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ω ∂iidLaw ν, τ ω ≠ ⊤) (k : ℕ) :
    IdentDistrib (block τ k) (block τ 0) (iidLaw ν) (iidLaw ν) := by
  have hm : ∀ j, Measurable (block τ j) := fun j _ hs => measurableSet_block_preimage hτ j _
  refine ⟨(hm k).aemeasurable, (hm 0).aemeasurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (hm k) hs, Measure.map_apply (hm 0) hs]
  exact measure_block_preimage_eq ν hτ hfin k s

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
theorem block_length_of_ne_top {τ : (ℕ → α) → ℕ∞} {k : ℕ} {ω : ℕ → α}
    (h : iterTime τ (k + 1) ω ≠ ⊤) :
    ((block τ k ω).length : ℕ∞) = iterTime τ (k + 1) ω - iterTime τ k ω := by
  unfold block
  rw [List.length_map, List.length_range]
  exact ENat.natCast_toNat (ne_top_of_le_ne_top h tsub_le_self)

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] in
/-- Reconstruction of the sequence from its blocks. -/
theorem flatten_block {τ : (ℕ → α) → ℕ∞} {ω : ℕ → α} (h : ∀ k, iterTime τ k ω ≠ ⊤) (k : ℕ) :
    ((List.range k).map fun j => block τ j ω).flatten =
      (List.range (iterTime τ k ω).toNat).map ω := by
  induction k with
  | zero => simp [iterTime_zero]
  | succ k ih =>
    obtain ⟨m0, hm0⟩ := ENat.ne_top_iff_exists.1 (h k)
    obtain ⟨m1, hm1⟩ := ENat.ne_top_iff_exists.1 (h (k + 1))
    have hle : m0 ≤ m1 := by
      have this : iterTime τ k ω ≤ iterTime τ (k + 1) ω := iterTime_mono τ ω (Nat.le_succ k)
      rw [← hm1, ← hm0] at this; exact_mod_cast this
    have hlen := block_length_of_ne_top (τ := τ) (k := k) (ω := ω) (h (k + 1))
    rw [← hm1, ← hm0, ← ENat.natCast_sub, Nat.cast_inj] at hlen
    rw [List.range_succ, List.map_append, List.flatten_append, ih, ← hm0, ← hm1]
    simp only [ENat.toNat_natCast, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    unfold block
    rw [← hm0, ← hm1]
    simp only [ENat.toNat_natCast]
    have : ((m0 + d : ℕ) : ℕ∞) - (m0 : ℕ∞) = d := by
      rw [Nat.cast_add]; exact enat_natCast_add_sub_cancel_left m0 d
    rw [this, ENat.toNat_natCast]
    rfl

end Basic

end BipolarBusemann.Infrastructure.Walk

end
