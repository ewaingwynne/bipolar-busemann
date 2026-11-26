/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Wald

/-!
# Time reversal and the first-maximum decomposition (FL3)

The reversal `ρ_k` of the first `k` coordinates preserves the i.i.d. law (`measurePreserving_revSeq`).
Consequences: `P[S_i > 0, 1 ≤ i ≤ k] = P[S_k > S_j, 0 ≤ j < k]` (`measure_posEvent_eq`) and the
first-maximum decomposition `1 = ∑_{k ≤ n} a_k b_{n-k}` (`sum_posProb_mul_negProb`), where
`a_k = P[S_i > 0, 1 ≤ i ≤ k]` and `b_m = P[S_i ≤ 0, 1 ≤ i ≤ m]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

/-- The index involution `i ↦ k - 1 - i` on `[0, k)`, identity beyond. -/
def revIdx (k : ℕ) (i : ℕ) : ℕ := if i < k then k - 1 - i else i

theorem revIdx_involutive (k : ℕ) : Function.Involutive (revIdx k) := by
  intro i
  unfold revIdx
  by_cases h : i < k
  · simp only [h, ite_true]
    have : k - 1 - i < k := by omega
    simp only [this, ite_true]
    omega
  · simp [h]

/-- The reversal of the first `k` coordinates. -/
def revSeq (k : ℕ) (ω : ℕ → ℤ) : ℕ → ℤ := fun i => ω (revIdx k i)

theorem revSeq_revSeq (k : ℕ) (ω : ℕ → ℤ) : revSeq k (revSeq k ω) = ω := by
  funext i; simp [revSeq, revIdx_involutive k i]

variable {p : Measure ℤ}

/-- Reversal of the first `k` steps preserves the i.i.d. law. -/
theorem measurePreserving_revSeq [IsProbabilityMeasure p] (k : ℕ) :
    MeasurePreserving (revSeq k) (iidLaw p) (iidLaw p) := by
  let e : ℕ ≃ ℕ := (revIdx_involutive k).toPerm
  have := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => p) e.symm
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply _, ?_⟩
  convert this using 2
  funext ω i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp [revSeq, e]

theorem walkSum_revSeq (k : ℕ) (ω : ℕ → ℤ) :
    ∀ i, i ≤ k → walkSum i (revSeq k ω) = walkSum k ω - walkSum (k - i) ω := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [walkSum_succ, ih (by omega)]
    have h1 : walkSum (k - i) ω = walkSum (k - (i + 1)) ω + ω (k - (i + 1)) := by
      have : k - i = (k - (i + 1)) + 1 := by omega
      rw [this, walkSum_succ]
    have h2 : revSeq k ω i = ω (k - (i + 1)) := by
      have hik : i < k := by omega
      simp only [revSeq, revIdx, hik, ↓reduceIte]
      congr 1; omega
    rw [h2, h1]; ring

/-- `{S_i > 0, 1 ≤ i ≤ k}`. -/
def posEvent (k : ℕ) : Set (ℕ → ℤ) := {ω | ∀ i, 1 ≤ i → i ≤ k → 0 < walkSum i ω}

/-- `{S_i ≤ 0, 1 ≤ i ≤ m}`. -/
def negEvent (m : ℕ) : Set (ℕ → ℤ) := {ω | ∀ i, 1 ≤ i → i ≤ m → walkSum i ω ≤ 0}

/-- `{S_j < S_k, 0 ≤ j < k}`: the time `k` is a strict running maximum. -/
def maxEvent (k : ℕ) : Set (ℕ → ℤ) := {ω | ∀ j, j < k → walkSum j ω < walkSum k ω}

theorem depsBelow_posEvent (k : ℕ) : DepsBelow k (posEvent k) := by
  intro ω ω' h
  simp only [posEvent, Set.mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  rw [walkSum_congr (m := i) (fun l hl => h l (by omega))]

theorem depsBelow_negEvent (m : ℕ) : DepsBelow m (negEvent m) := by
  intro ω ω' h
  simp only [negEvent, Set.mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  rw [walkSum_congr (m := i) (fun l hl => h l (by omega))]

theorem depsBelow_maxEvent (k : ℕ) : DepsBelow k (maxEvent k) := by
  intro ω ω' h
  simp only [maxEvent, Set.mem_ofPred_eq]
  rw [walkSum_congr (m := k) h]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [walkSum_congr (m := j) (fun l hl => h l (by omega))]

theorem measurableSet_posEvent (k : ℕ) : MeasurableSet (posEvent k) :=
  (depsBelow_posEvent k).measurableSet
theorem measurableSet_negEvent (k : ℕ) : MeasurableSet (negEvent k) :=
  (depsBelow_negEvent k).measurableSet
theorem measurableSet_maxEvent (k : ℕ) : MeasurableSet (maxEvent k) :=
  (depsBelow_maxEvent k).measurableSet

theorem revSeq_preimage_posEvent (k : ℕ) : revSeq k ⁻¹' posEvent k = maxEvent k := by
  ext ω
  simp only [Set.mem_preimage, posEvent, maxEvent, Set.mem_ofPred_eq]
  constructor
  · intro h j hj
    have := h (k - j) (by omega) (by omega)
    rw [walkSum_revSeq k ω _ (by omega), show k - (k - j) = j by omega] at this
    linarith
  · intro h i hi1 hik
    rw [walkSum_revSeq k ω _ hik]
    have := h (k - i) (by omega)
    linarith

/-- Reversal: `P[S_i > 0, 1 ≤ i ≤ k] = P[S_k > S_j, 0 ≤ j < k]`. -/
theorem measure_posEvent_eq_maxEvent [IsProbabilityMeasure p] (k : ℕ) :
    iidLaw p (posEvent k) = iidLaw p (maxEvent k) := by
  rw [← revSeq_preimage_posEvent k,
    (measurePreserving_revSeq (p := p) k).measure_preimage (measurableSet_posEvent k).nullMeasurableSet]

/-- `a_k = P[S_i > 0, 1 ≤ i ≤ k]`. -/
def posProb (p : Measure ℤ) (k : ℕ) : ℝ := (iidLaw p).real (posEvent k)

/-- `b_m = P[S_i ≤ 0, 1 ≤ i ≤ m]`. -/
def negProb (p : Measure ℤ) (m : ℕ) : ℝ := (iidLaw p).real (negEvent m)

theorem posProb_nonneg (k : ℕ) : 0 ≤ posProb p k := measureReal_nonneg
theorem negProb_nonneg (k : ℕ) : 0 ≤ negProb p k := measureReal_nonneg

@[simp] theorem posProb_zero [IsProbabilityMeasure p] : posProb p 0 = 1 := by
  have : posEvent 0 = Set.univ := by
    ext ω; simp only [posEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i h1 h2; omega
  simp [posProb, this]

@[simp] theorem negProb_zero [IsProbabilityMeasure p] : negProb p 0 = 1 := by
  have : negEvent 0 = Set.univ := by
    ext ω; simp only [negEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i h1 h2; omega
  simp [negProb, this]

theorem posProb_anti [IsProbabilityMeasure p] : Antitone (posProb p) := by
  refine antitone_nat_of_succ_le fun k => ?_
  refine measureReal_mono (fun ω hω i h1 h2 => hω i h1 (by omega))
  
theorem negProb_anti [IsProbabilityMeasure p] : Antitone (negProb p) := by
  refine antitone_nat_of_succ_le fun k => ?_
  refine measureReal_mono (fun ω hω i h1 h2 => hω i h1 (by omega))

theorem posProb_le_one [IsProbabilityMeasure p] (k : ℕ) : posProb p k ≤ 1 := measureReal_le_one
theorem negProb_le_one [IsProbabilityMeasure p] (k : ℕ) : negProb p k ≤ 1 := measureReal_le_one

theorem posProb_eq_maxEvent [IsProbabilityMeasure p] (k : ℕ) :
    posProb p k = (iidLaw p).real (maxEvent k) := by
  simp only [posProb, Measure.real, measure_posEvent_eq_maxEvent]

/-- The "first maximum at `k`" event for the walk observed up to time `n`. -/
def firstMaxEvent (n k : ℕ) : Set (ℕ → ℤ) :=
  maxEvent k ∩ shiftN k ⁻¹' negEvent (n - k)

theorem measure_firstMaxEvent [IsProbabilityMeasure p] (n k : ℕ) :
    iidLaw p (firstMaxEvent n k) = iidLaw p (maxEvent k) * iidLaw p (negEvent (n - k)) :=
  prob_inter_shiftN p (depsBelow_maxEvent k) (measurableSet_maxEvent k) 0
    (measurableSet_negEvent _)

theorem firstMaxEvent_iff (n k : ℕ) (ω : ℕ → ℤ) :
    ω ∈ firstMaxEvent n k ↔ (∀ j < k, walkSum j ω < walkSum k ω) ∧
      ∀ j, k ≤ j → j ≤ n → walkSum j ω ≤ walkSum k ω := by
  simp only [firstMaxEvent, maxEvent, negEvent, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_ofPred_eq]
  refine and_congr Iff.rfl ⟨fun h j hkj hjn => ?_, fun h i h1 h2 => ?_⟩
  · rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · exact le_rfl
    · have := h (j - k) (by omega) (by omega)
      have e := walkSum_add_shift k (j - k) ω
      rw [show k + (j - k) = j by omega] at e
      linarith
  · have := h (k + i) (by omega) (by omega)
    rw [walkSum_add_shift] at this
    linarith

theorem firstMaxEvent_disjoint (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (n + 1))) (firstMaxEvent n) := by
  intro k hk l hl hkl
  simp only [Finset.coe_range, Set.mem_Iio] at hk hl
  refine Set.disjoint_left.2 fun ω h1 h2 => ?_
  rw [firstMaxEvent_iff] at h1 h2
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · have a := h2.1 k hlt
    have b := h1.2 l hlt.le (by omega)
    linarith
  · have a := h1.1 l hlt
    have b := h2.2 k hlt.le (by omega)
    linarith

theorem iUnion_firstMaxEvent (n : ℕ) :
    (⋃ k ∈ Finset.range (n + 1), firstMaxEvent n k) = Set.univ := by
  refine Set.eq_univ_of_forall fun ω => ?_
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun j => walkSum j ω) ⟨0, by simp⟩
  have hex : ∃ j, j ≤ n ∧ walkSum j ω = walkSum x ω :=
    ⟨x, by simpa [Nat.lt_succ_iff] using hx, rfl⟩
  classical
  let k := Nat.find hex
  have hk : k ≤ n ∧ walkSum k ω = walkSum x ω := Nat.find_spec hex
  simp only [Set.mem_iUnion, Finset.mem_range]
  refine ⟨k, by omega, (firstMaxEvent_iff n k ω).2 ⟨fun j hj => ?_, fun j hkj hjn => ?_⟩⟩
  · have hjmin := Nat.find_min hex hj
    have hle := hmax j (by simp; omega)
    rw [hk.2]
    refine lt_of_le_of_ne hle fun h => hjmin ⟨by omega, h⟩
  · rw [hk.2]; exact hmax j (by simp; omega)

/-- **First-maximum decomposition**: `1 = ∑_{k ≤ n} a_k b_{n-k}`. -/
theorem sum_posProb_mul_negProb [IsProbabilityMeasure p] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), posProb p k * negProb p (n - k) = 1 := by
  have hmeas : ∀ k ∈ Finset.range (n + 1), MeasurableSet (firstMaxEvent n k) := fun k _ =>
    (measurableSet_maxEvent k).inter ((measurable_shiftN k) (measurableSet_negEvent _))
  have h1 : iidLaw p (⋃ k ∈ Finset.range (n + 1), firstMaxEvent n k) =
      ∑ k ∈ Finset.range (n + 1), iidLaw p (firstMaxEvent n k) :=
    measure_biUnion_finset (firstMaxEvent_disjoint n) hmeas
  rw [iUnion_firstMaxEvent, measure_univ] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)] at h2
  simp only [ENNReal.toReal_one] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [measure_firstMaxEvent, ENNReal.toReal_mul, posProb_eq_maxEvent]
  rfl

end BipolarBusemann.Infrastructure.Walk.Fluct
