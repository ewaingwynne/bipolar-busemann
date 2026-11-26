/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Persistence

/-!
# The strict descending ladder process (FL6, design F3)

For the walk `S_n = ω 0 + ⋯ + ω (n-1)` on `iidLaw p`, `T = negTime` is the first time `S < 0`.  The
ladder times are `T_0 = 0`, `T_{k+1} = T_k + T ∘ θ_{T_k}` (`ladderTime = iterTime negTime`), i.e.
`T_{k+1}` is the first `j > T_k` with `S_j < S_{T_k}` (`ladderTime_succ_spec`), and the ladder heights
are `H_k = -S_{T_k}`.

Main results: all `T_k` are coordinate stopping times (`isCoordStoppingTime_ladderTime`), almost
surely finite (`ae_ladderTime_ne_top`); the increments `(H_{k+1} - H_k, T_{k+1} - T_k)` are i.i.d.
with the law of `(H_1, T_1)` (`iIndepFun_ladderStep`, `identDistrib_ladderStep`,
`ae_ladderHeight_eq_sum`); `H_k ≥ k` almost surely (`ae_ladderHeight_ge`); and the restart identity
`H_{m+j}(ω) = H_m(ω) + H_j(θ_{T_m} ω)` (`ladderHeight_add`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

variable {p : Measure ℤ}

theorem negTime_eq_iff (n : ℕ) (ω : ℕ → ℤ) :
    negTime ω = n ↔ (n = 0 ∨ ω ∈ nonnegEvent (n - 1)) ∧ ω ∉ nonnegEvent n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exact Or.inl h0
      · right
        rw [← lt_negTime_iff, h]
        exact_mod_cast Nat.sub_lt hpos one_pos
    · rw [← lt_negTime_iff, h]; exact lt_irrefl _
  · rintro ⟨h1, h2⟩
    have hle : negTime ω ≤ n := by
      by_contra hc
      exact h2 ((lt_negTime_iff n ω).1 (not_le.1 hc))
    have hne : negTime ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
    have hmn : m ≤ n := by rw [← hm] at hle; exact_mod_cast hle
    rcases h1 with h0 | h1
    · rw [← hm]; congr 1; omega
    · have := (lt_negTime_iff (n - 1) ω).2 h1
      rw [← hm] at this
      have : n - 1 < m := by exact_mod_cast this
      rw [← hm]; congr 1; omega

theorem isCoordStoppingTime_negTime : IsCoordStoppingTime negTime := by
  intro n ω ω' h
  simp only [Set.mem_ofPred_eq, negTime_eq_iff]
  have e1 : ω ∈ nonnegEvent n ↔ ω' ∈ nonnegEvent n := depsBelow_nonnegEvent n ω ω' h
  have e2 : ω ∈ nonnegEvent (n - 1) ↔ ω' ∈ nonnegEvent (n - 1) :=
    depsBelow_nonnegEvent (n - 1) ω ω' (fun i hi => h i (by omega))
  rw [e1, e2]

theorem walkSum_negTime_lt {ω : ℕ → ℤ} {n : ℕ} (h : negTime ω = n) : walkSum n ω < 0 := by
  rw [negTime_eq_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp only [nonnegEvent, Set.mem_ofPred_eq, not_forall, not_le] at h2
  obtain ⟨i, hi, hneg⟩ := h2
  rcases h1 with h0 | h1
  · have : i = 0 := by omega
    subst this; simp at hneg
  · by_cases hin : i ≤ n - 1
    · exact absurd (h1 i hin) (not_le.2 hneg)
    · have : i = n := by omega
      rwa [this] at hneg

theorem negTime_le_of_walkSum_lt {ω : ℕ → ℤ} {i : ℕ} (h : walkSum i ω < 0) : negTime ω ≤ i := by
  by_contra hc
  have := (lt_negTime_iff i ω).1 (not_le.1 hc)
  exact absurd (this i le_rfl) (not_le.2 h)

theorem walkSum_ge_of_lt_negTime {ω : ℕ → ℤ} {i : ℕ} (h : (i : ℕ∞) < negTime ω) :
    0 ≤ walkSum i ω := (lt_negTime_iff i ω).1 h i le_rfl


/-! ### The ladder process -/

/-- The ladder times `T_0 = 0`, `T_{k+1} = T_k + T ∘ θ_{T_k}`. -/
def ladderTime (k : ℕ) : (ℕ → ℤ) → ℕ∞ := iterTime negTime k

/-- The ladder heights `H_k = -S_{T_k}` (`0` on `{T_k = ⊤}`). -/
def ladderHeight (k : ℕ) (ω : ℕ → ℤ) : ℤ := -walkSum (ladderTime k ω).toNat ω

/-- The `k`-th height increment `-(sum of the k-th block)`, equal to `H_{k+1} - H_k` a.s. -/
def ladderInc (k : ℕ) (ω : ℕ → ℤ) : ℤ := -(block negTime k ω).sum

/-- The `k`-th time increment, the length of the `k`-th block (`T_{k+1} - T_k` a.s.). -/
def ladderDur (k : ℕ) (ω : ℕ → ℤ) : ℕ := (block negTime k ω).length

theorem ladderTime_zero (ω : ℕ → ℤ) : ladderTime 0 ω = 0 := rfl

theorem ladderTime_one (ω : ℕ → ℤ) : ladderTime 1 ω = negTime ω := iterTime_one _ _

theorem ladderTime_succ (k : ℕ) (ω : ℕ → ℤ) :
    ladderTime (k + 1) ω = ladderTime k ω + negTime (shiftN (ladderTime k ω).toNat ω) := rfl

@[simp] theorem ladderHeight_zero (ω : ℕ → ℤ) : ladderHeight 0 ω = 0 := by
  simp [ladderHeight, ladderTime_zero]

theorem isCoordStoppingTime_ladderTime (k : ℕ) : IsCoordStoppingTime (ladderTime k) :=
  isCoordStoppingTime_negTime.iterTime k

theorem ladderTime_mono (ω : ℕ → ℤ) : Monotone fun k => ladderTime k ω := iterTime_mono _ ω

theorem ladderTime_add_of_eq {m n : ℕ} {ω : ℕ → ℤ} (h : ladderTime m ω = n) (j : ℕ) :
    ladderTime (m + j) ω = n + ladderTime j (shiftN n ω) := by
  induction j with
  | zero => simp [ladderTime_zero, h]
  | succ j ih =>
    rw [← add_assoc, ladderTime_succ, ih, ladderTime_succ]
    generalize hI : ladderTime j (shiftN n ω) = I
    induction I using ENat.recTopCoe with
    | top => simp
    | coe a =>
      simp only [ENat.toNat_natCast]
      rw [add_assoc, ← Nat.cast_add, ENat.toNat_natCast]
      congr 3
      funext i
      simp only [shiftN]
      congr 1; omega

theorem ladderHeight_add {m n j : ℕ} {ω : ℕ → ℤ} (h : ladderTime m ω = n)
    (hj : ladderTime j (shiftN n ω) ≠ ⊤) :
    ladderHeight (m + j) ω = ladderHeight m ω + ladderHeight j (shiftN n ω) := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hj
  have e := ladderTime_add_of_eq h j
  rw [← ha, ← Nat.cast_add] at e
  unfold ladderHeight
  rw [e, h, ← ha]
  simp only [ENat.toNat_natCast]
  rw [walkSum_add_shift]
  ring


theorem ladderTime_ne_top_of_succ {k : ℕ} {ω : ℕ → ℤ} (h : ladderTime (k + 1) ω ≠ ⊤) :
    ladderTime k ω ≠ ⊤ :=
  ne_top_of_le_ne_top h (ladderTime_mono ω (Nat.le_succ k))

theorem ladderTime_ne_top_of_le {k l : ℕ} {ω : ℕ → ℤ} (hkl : k ≤ l) (h : ladderTime l ω ≠ ⊤) :
    ladderTime k ω ≠ ⊤ :=
  ne_top_of_le_ne_top h (ladderTime_mono ω hkl)

theorem ae_ladderTime_ne_top [SkipFreeStepLaw p] (k : ℕ) :
    ∀ᵐ ω ∂(iidLaw p), ladderTime k ω ≠ ⊤ :=
  ae_iterTime_ne_top p isCoordStoppingTime_negTime ae_negTime_ne_top k

theorem list_sum_map_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem ladderInc_eq_height_one {k n : ℕ} {ω : ℕ → ℤ} (h : ladderTime k ω = n) :
    ladderInc k ω = ladderHeight 1 (shiftN n ω) := by
  unfold ladderInc ladderHeight
  rw [show block negTime k ω = block negTime 0 (shiftN n ω) from block_eq_block_zero_shift h]
  unfold block
  rw [iterTime_zero, iterTime_one, ladderTime_one, list_sum_map_range]
  simp [walkSum, shiftN]


theorem one_le_ladderHeight_one {ω : ℕ → ℤ} (h : negTime ω ≠ ⊤) : 1 ≤ ladderHeight 1 ω := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  have := walkSum_negTime_lt hn.symm
  unfold ladderHeight
  rw [ladderTime_one, ← hn, ENat.toNat_natCast]
  omega

theorem ladderTime_one_shift_ne_top {k n : ℕ} {ω : ℕ → ℤ} (hk : ladderTime k ω = n)
    (h : ladderTime (k + 1) ω ≠ ⊤) : negTime (shiftN n ω) ≠ ⊤ := by
  have e := ladderTime_add_of_eq hk 1
  rw [ladderTime_one] at e
  intro ht
  rw [e, ht] at h
  simp at h

theorem ladderHeight_succ {k n : ℕ} {ω : ℕ → ℤ} (hk : ladderTime k ω = n)
    (h : ladderTime (k + 1) ω ≠ ⊤) :
    ladderHeight (k + 1) ω = ladderHeight k ω + ladderInc k ω := by
  have h1 := ladderTime_one_shift_ne_top hk h
  rw [ladderInc_eq_height_one hk]
  exact ladderHeight_add (j := 1) hk (by rwa [ladderTime_one])

theorem one_le_ladderInc {k : ℕ} {ω : ℕ → ℤ} (h : ladderTime (k + 1) ω ≠ ⊤) :
    1 ≤ ladderInc k ω := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ladderTime_ne_top_of_succ h)
  rw [ladderInc_eq_height_one hn.symm]
  exact one_le_ladderHeight_one (ladderTime_one_shift_ne_top hn.symm h)

theorem ladderHeight_eq_sum {k : ℕ} {ω : ℕ → ℤ} (h : ladderTime k ω ≠ ⊤) :
    ladderHeight k ω = ∑ i ∈ Finset.range k, ladderInc i ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ladderTime_ne_top_of_succ h)
    rw [ladderHeight_succ hn.symm h, ih (ladderTime_ne_top_of_succ h), Finset.sum_range_succ]

theorem le_ladderHeight {k : ℕ} {ω : ℕ → ℤ} (h : ladderTime k ω ≠ ⊤) : (k : ℤ) ≤ ladderHeight k ω := by
  rw [ladderHeight_eq_sum h]
  calc (k : ℤ) = ∑ _i ∈ Finset.range k, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      one_le_ladderInc (ladderTime_ne_top_of_le (Finset.mem_range.1 hi) h)

theorem ladderHeight_strictMono_of_finite {k l : ℕ} {ω : ℕ → ℤ} (hkl : k < l)
    (h : ladderTime l ω ≠ ⊤) : ladderHeight k ω < ladderHeight l ω := by
  rw [ladderHeight_eq_sum h, ladderHeight_eq_sum (ladderTime_ne_top_of_le hkl.le h)]
  have : ∑ i ∈ Finset.range l, ladderInc i ω =
      ∑ i ∈ Finset.range k, ladderInc i ω + ∑ i ∈ Finset.Ico k l, ladderInc i ω :=
    (Finset.sum_range_add_sum_Ico _ hkl.le).symm
  rw [this]
  have : 0 < ∑ i ∈ Finset.Ico k l, ladderInc i ω :=
    Finset.sum_pos (fun i hi => lt_of_lt_of_le one_pos
      (one_le_ladderInc (ladderTime_ne_top_of_le (Finset.mem_Ico.1 hi).2 h)))
      ⟨k, Finset.mem_Ico.2 ⟨le_rfl, hkl⟩⟩
  omega

theorem ladderHeight_mono_of_finite {k l : ℕ} {ω : ℕ → ℤ} (hkl : k ≤ l)
    (h : ladderTime l ω ≠ ⊤) : ladderHeight k ω ≤ ladderHeight l ω := by
  rcases hkl.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (ladderHeight_strictMono_of_finite hlt h).le

theorem ae_ladderHeight_eq_sum [SkipFreeStepLaw p] :
    ∀ᵐ ω ∂(iidLaw p), ∀ k : ℕ, ladderHeight k ω = ∑ i ∈ Finset.range k, ladderInc i ω := by
  filter_upwards [ae_all_iff.2 (fun k => ae_ladderTime_ne_top (p := p) k)] with ω h k
  exact ladderHeight_eq_sum (h k)

theorem ae_ladderHeight_ge [SkipFreeStepLaw p] :
    ∀ᵐ ω ∂(iidLaw p), ∀ k : ℕ, (k : ℤ) ≤ ladderHeight k ω := by
  filter_upwards [ae_all_iff.2 (fun k => ae_ladderTime_ne_top (p := p) k)] with ω h k
  exact le_ladderHeight (h k)

/-- Characterisation of `T_{k+1}`: the first `j > T_k` with `S_j < S_{T_k}` (equivalently
`S_j < -H_k`). -/
theorem ladderTime_succ_spec {k n m : ℕ} {ω : ℕ → ℤ} (hk : ladderTime k ω = n)
    (hm : ladderTime (k + 1) ω = m) :
    n < m ∧ walkSum m ω < walkSum n ω ∧ ∀ j, n < j → j < m → walkSum n ω ≤ walkSum j ω := by
  have hne : negTime (shiftN n ω) ≠ ⊤ := ladderTime_one_shift_ne_top hk (by rw [hm]; exact ENat.natCast_ne_top m)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hne
  have e := ladderTime_add_of_eq hk 1
  rw [ladderTime_one, ← hd, ← Nat.cast_add] at e
  rw [hm] at e
  have hmd : m = n + d := by exact_mod_cast e
  have hneg := walkSum_negTime_lt hd.symm
  have hpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at hneg
    · exact h0
  have hs : ∀ j, walkSum (n + j) ω = walkSum n ω + walkSum j (shiftN n ω) := fun j =>
    walkSum_add_shift n j ω
  refine ⟨by omega, ?_, fun j hnj hjm => ?_⟩
  · rw [hmd, hs]; omega
  · have := walkSum_ge_of_lt_negTime (ω := shiftN n ω) (i := j - n) (by
      rw [← hd]; exact_mod_cast (by omega : j - n < d))
    have := hs (j - n)
    rw [show n + (j - n) = j by omega] at this
    omega

/-! ### I.i.d. structure -/

/-- The `k`-th increment of the ladder process: `(H_{k+1} - H_k, T_{k+1} - T_k)`. -/
def ladderStep (k : ℕ) (ω : ℕ → ℤ) : ℤ × ℕ := (ladderInc k ω, ladderDur k ω)

theorem ladderStep_eq_comp (k : ℕ) :
    ladderStep k = (fun l : List ℤ => (-l.sum, l.length)) ∘ block negTime k := rfl

theorem iIndepFun_ladderStep [SkipFreeStepLaw p] :
    iIndepFun (fun k => ladderStep k) (iidLaw p) := by
  have := (iIndepFun_block p isCoordStoppingTime_negTime ae_negTime_ne_top).comp
    (fun _ (l : List ℤ) => ((-l.sum, l.length) : ℤ × ℕ)) (fun _ => measurable_from_top)
  exact this

theorem identDistrib_ladderStep [SkipFreeStepLaw p] (k : ℕ) :
    IdentDistrib (ladderStep k) (ladderStep 0) (iidLaw p) (iidLaw p) :=
  (identDistrib_block p isCoordStoppingTime_negTime ae_negTime_ne_top k).comp
    (u := fun l : List ℤ => ((-l.sum, l.length) : ℤ × ℕ)) measurable_from_top

theorem iIndepFun_ladderInc [SkipFreeStepLaw p] :
    iIndepFun (fun k => ladderInc k) (iidLaw p) :=
  iIndepFun_ladderStep.comp (fun _ (x : ℤ × ℕ) => x.1) (fun _ => measurable_fst)

theorem identDistrib_ladderInc [SkipFreeStepLaw p] (k : ℕ) :
    IdentDistrib (ladderInc k) (ladderInc 0) (iidLaw p) (iidLaw p) :=
  (identDistrib_ladderStep k).comp (u := fun x : ℤ × ℕ => x.1) measurable_fst

theorem ladderInc_zero (ω : ℕ → ℤ) : ladderInc 0 ω = ladderHeight 1 ω := by
  rw [ladderInc_eq_height_one (n := 0) (by rfl)]
  congr 1; funext i; simp [shiftN]


theorem ladderInc_eq_sub {k : ℕ} {ω : ℕ → ℤ} (h : ladderTime (k + 1) ω ≠ ⊤) :
    ladderInc k ω = ladderHeight (k + 1) ω - ladderHeight k ω := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ladderTime_ne_top_of_succ h)
  rw [ladderHeight_succ hn.symm h]; ring

theorem ladderDur_eq_sub {k : ℕ} {ω : ℕ → ℤ} (h : ladderTime (k + 1) ω ≠ ⊤) :
    (ladderDur k ω : ℕ∞) = ladderTime (k + 1) ω - ladderTime k ω :=
  block_length_of_ne_top h

end BipolarBusemann.Infrastructure.Walk.Fluct
