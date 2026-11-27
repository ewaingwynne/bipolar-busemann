/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Quadrant.RegenLaw

/-!
# I.i.d. bead segments between cut times (G2, `bg25:eq4.11`)

`Zseg ω j = ω|[T_{j-1}, T_j)` is the `j`-th segment (a finite word, `j ≥ 1`).  Under `P̂₀`, given that
there are almost surely infinitely many cut times (`hae`), the segments are i.i.d.:

* `measure_Zseg_one_inter_shift`: `P̂₀(Z_1 = w ∩ θ_{|w|}⁻¹ E) = P̂₀(Z_1 = w) · P̂₀(E)`;
* `measure_Ev`: `P̂₀(Z_1 ∈ B_0, …, Z_k ∈ B_{k-1}) = ∏ P̂₀(Z_1 ∈ B_i)`;
* `iIndepFun_Zseg`, `identDistrib_Zseg`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace BipolarBusemann.Internal.Quadrant.Regen

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {lstep rstep : α → ℤ}

/-- The word `ω a, …, ω (b - 1)` (empty if `b ≤ a`). -/
def seg (ω : ℕ → α) (a b : ℕ) : List α := (List.range (b - a)).map fun i => ω (a + i)

theorem length_seg (ω : ℕ → α) (a b : ℕ) : (seg ω a b).length = b - a := by simp [seg]

theorem seg_shift (ω : ℕ → α) (a x y : ℕ) : seg ω (a + x) (a + y) = seg (shiftN a ω) x y := by
  unfold seg
  rw [show a + y - (a + x) = y - x by omega]
  refine List.map_congr_left fun i _ => ?_
  simp [shiftN, add_assoc]

theorem seg_eq_iff (ω : ℕ → α) (a b : ℕ) (w : List α) :
    seg ω a b = w ↔ b - a = w.length ∧ ω ∈ fixedCylAt a w := by
  rw [mem_fixedCylAt_iff]
  constructor
  · rintro rfl
    refine ⟨(length_seg _ _ _).symm, fun i hi => ?_⟩
    simp [seg]
  · rintro ⟨h1, h2⟩
    refine List.ext_getElem (by rw [length_seg, h1]) fun i hi hi' => ?_
    simp only [seg, List.getElem_map, List.getElem_range]
    exact h2 i hi'

/-- The `j`-th segment `Z_j = ω|[T_{j-1}, T_j)` (`j ≥ 1`). -/
def Zseg (lstep rstep : α → ℤ) (ω : ℕ → α) (j : ℕ) : List α :=
  seg ω (cutTime lstep rstep ω (j - 1)) (cutTime lstep rstep ω j)

theorem Zseg_one_eq_iff (ω : ℕ → α) (w : List α) :
    Zseg lstep rstep ω 1 = w ↔ cutTime lstep rstep ω 1 = w.length ∧ ω ∈ fixedCyl w := by
  have h := seg_eq_iff ω 0 (cutTime lstep rstep ω 1) w
  have e : fixedCylAt 0 w = fixedCyl w := by
    ext ζ; rw [mem_fixedCylAt_iff, mem_fixedCyl_iff]; simp
  rw [e] at h
  simpa [Zseg, cutTime_zero] using h

theorem length_Zseg_one (ω : ℕ → α) :
    (Zseg lstep rstep ω 1).length = cutTime lstep rstep ω 1 := by
  simp [Zseg, length_seg, cutTime_zero]

theorem Zseg_shift {ω : ℕ → α} (hinf : {n | ω ∈ Gs lstep rstep n}.Infinite) (i : ℕ) :
    Zseg lstep rstep ω (i + 2) =
      Zseg lstep rstep (shiftN (cutTime lstep rstep ω 1) ω) (i + 1) := by
  have h1 := cutTime_succ_add hinf (i + 1)
  have h2 := cutTime_succ_add hinf i
  simp only [Zseg, show i + 2 - 1 = i + 1 from rfl, show i + 1 - 1 = i from rfl]
  rw [show i + 2 = (i + 1) + 1 from rfl, h1]
  cases i with
  | zero =>
    have e := seg_shift ω (cutTime lstep rstep ω 1) 0 (cutTime lstep rstep
      (shiftN (cutTime lstep rstep ω 1) ω) 1)
    simpa [cutTime_zero] using e
  | succ i =>
    rw [h2, seg_shift]

section Measurability

variable [Nonempty α]

theorem measurableSet_cutTime_eq (m n : ℕ) :
    MeasurableSet {ω : ℕ → α | cutTime lstep rstep ω m = n} := by
  cases m with
  | zero =>
    by_cases h : n = 0
    · simp [cutTime_zero, h]
    · simp [cutTime_zero, Ne.symm h]
  | succ m => exact measurableSet_cutTime_succ_eq m n

theorem measurableSet_seg_eq (a b : ℕ) (w : List α) :
    MeasurableSet {ω : ℕ → α | seg ω a b = w} := by
  by_cases h : b - a = w.length
  · have : {ω : ℕ → α | seg ω a b = w} = fixedCylAt a w := by
      ext ω; rw [Set.mem_ofPred_eq, seg_eq_iff]; simp [h]
    rw [this]
    exact measurable_shiftN a (measurableSet_fixedCyl w)
  · have : {ω : ℕ → α | seg ω a b = w} = ∅ := by
      ext ω; rw [Set.mem_ofPred_eq, seg_eq_iff]; simp [h]
    rw [this]; exact MeasurableSet.empty

theorem measurableSet_Zseg_eq (j : ℕ) (w : List α) :
    MeasurableSet {ω : ℕ → α | Zseg lstep rstep ω j = w} := by
  have : {ω : ℕ → α | Zseg lstep rstep ω j = w} =
      ⋃ p : ℕ × ℕ, {ω | cutTime lstep rstep ω (j - 1) = p.1} ∩
        {ω | cutTime lstep rstep ω j = p.2} ∩ {ω | seg ω p.1 p.2 = w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Zseg]
    constructor
    · intro h; exact ⟨(_, _), ⟨rfl, rfl⟩, h⟩
    · rintro ⟨p, ⟨h1, h2⟩, h3⟩
      rw [h1, h2]; exact h3
  rw [this]
  exact MeasurableSet.iUnion fun p =>
    ((measurableSet_cutTime_eq _ _).inter (measurableSet_cutTime_eq _ _)).inter
      (measurableSet_seg_eq _ _ _)

theorem measurableSet_Zseg_mem (j : ℕ) (S : Set (List α)) :
    MeasurableSet {ω : ℕ → α | Zseg lstep rstep ω j ∈ S} := by
  have : {ω : ℕ → α | Zseg lstep rstep ω j ∈ S} = ⋃ w ∈ S, {ω | Zseg lstep rstep ω j = w} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion S.to_countable fun w _ => measurableSet_Zseg_eq j w

end Measurability

/-- The event `{Z_1 ∈ B_0, …, Z_k ∈ B_{k-1}}`. -/
def Ev (lstep rstep : α → ℤ) (k : ℕ) (B : ℕ → Set (List α)) : Set (ℕ → α) :=
  {ω | ∀ i < k, Zseg lstep rstep ω (i + 1) ∈ B i}

theorem measurableSet_Ev [Nonempty α] (k : ℕ) (B : ℕ → Set (List α)) :
    MeasurableSet (Ev lstep rstep k B) := by
  have : Ev lstep rstep k B = ⋂ i ∈ Finset.range k, {ω | Zseg lstep rstep ω (i + 1) ∈ B i} := by
    ext ω; simp [Ev]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurableSet_Zseg_mem _ _

theorem Ev_zero (B : ℕ → Set (List α)) : Ev lstep rstep 0 B = Set.univ := by
  ext ω; simp [Ev]

theorem Ev_one (B : ℕ → Set (List α)) :
    Ev lstep rstep 1 B = {ω | Zseg lstep rstep ω 1 ∈ B 0} := by
  ext ω; simp [Ev]

theorem mem_Ev_succ_iff {ω : ℕ → α} (hinf : {n | ω ∈ Gs lstep rstep n}.Infinite) (k : ℕ)
    (B : ℕ → Set (List α)) :
    ω ∈ Ev lstep rstep (k + 1) B ↔
      ∃ w ∈ B 0 \ {[]}, Zseg lstep rstep ω 1 = w ∧
        shiftN w.length ω ∈ Ev lstep rstep k (fun i => B (i + 1)) := by
  constructor
  · intro h
    have h0 : Zseg lstep rstep ω 1 ∈ B 0 := h 0 (by omega)
    have hl : cutTime lstep rstep ω 1 = (Zseg lstep rstep ω 1).length :=
      (length_Zseg_one ω).symm
    refine ⟨Zseg lstep rstep ω 1, ⟨h0, ?_⟩, rfl, ?_⟩
    · intro hnil
      have : 1 ≤ cutTime lstep rstep ω 1 := one_le_cutTime_succ hinf 0
      rw [Set.mem_singleton_iff] at hnil
      rw [hnil] at hl; simp at hl; omega
    · intro i hi
      rw [← hl, ← Zseg_shift hinf]
      exact h (i + 1) (by omega)
  · rintro ⟨w, ⟨hw, -⟩, hz, hE⟩ i hi
    cases i with
    | zero => rw [hz]; exact hw
    | succ i =>
      have hl : cutTime lstep rstep ω 1 = w.length := by rw [← hz, length_Zseg_one]
      have := hE i (by omega)
      rw [← hl, ← Zseg_shift hinf] at this
      exact this

variable {q : Measure α} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- **Regeneration for the first segment**: `P̂₀(Z_1 = w ∩ θ_{|w|}⁻¹ E) = P̂₀(Z_1 = w) P̂₀(E)`
for `w ≠ []`. -/
theorem measure_Zseg_one_inter_shift (w : List α) (hw : w ≠ []) {E : Set (ℕ → α)}
    (hE : MeasurableSet E) :
    Phat q lstep 0 ({ω | Zseg lstep rstep ω 1 = w} ∩ shiftN w.length ⁻¹' E) =
      Phat q lstep 0 {ω | Zseg lstep rstep ω 1 = w} * Phat q lstep 0 E := by
  have e : {ω : ℕ → α | Zseg lstep rstep ω 1 = w} =
      {ω | cutTime lstep rstep ω (0 + 1) = w.length} ∩ fixedCyl w := by
    ext ω; rw [Set.mem_ofPred_eq, Zseg_one_eq_iff]; rfl
  rw [e]
  exact Phat_cutTime_inter_cyl_shift 0 w (List.length_pos_iff.2 hw) hE

section Product

variable [Nonempty α]

/-- One step of the product formula for the i.i.d. segments. -/
theorem measure_Ev_succ_aux (hae : ∀ᵐ ω ∂(Phat q lstep 0), {n | ω ∈ Gs lstep rstep n}.Infinite)
    (k : ℕ) (B : ℕ → Set (List α)) :
    Phat q lstep 0 (Ev lstep rstep (k + 1) B) =
      (∑' w : (B 0 \ {[]} : Set (List α)), Phat q lstep 0 {ω | Zseg lstep rstep ω 1 = w}) *
        Phat q lstep 0 (Ev lstep rstep k (fun i => B (i + 1))) := by
  set s : Set (List α) := B 0 \ {[]} with hs
  set B' : ℕ → Set (List α) := fun i => B (i + 1) with hB'
  have hEm := measurableSet_Ev (lstep := lstep) (rstep := rstep) k B'
  have hset : Ev lstep rstep (k + 1) B =ᵐ[Phat q lstep 0]
      ⋃ w ∈ s, ({ω | Zseg lstep rstep ω 1 = w} ∩ shiftN w.length ⁻¹' Ev lstep rstep k B') := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hae] with ω hω
    rw [mem_Ev_succ_iff hω]
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨fun ⟨w, h1, h2, h3⟩ => ⟨w, h1, h2, h3⟩, fun ⟨w, h1, h2, h3⟩ => ⟨w, h1, h2, h3⟩⟩
  rw [measure_congr hset, measure_biUnion s.to_countable]
  · rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun w => ?_
    exact measure_Zseg_one_inter_shift (w : List α) (fun h => w.2.2 h) hEm
  · intro w _ w' _ hne
    refine Set.disjoint_left.2 fun ω h h' => hne ?_
    exact h.1.symm.trans h'.1
  · intro w _
    exact (measurableSet_Zseg_eq 1 w).inter (measurable_shiftN _ hEm)

theorem measure_Ev_one (hae : ∀ᵐ ω ∂(Phat q lstep 0), {n | ω ∈ Gs lstep rstep n}.Infinite)
    (B : ℕ → Set (List α)) :
    Phat q lstep 0 (Ev lstep rstep 1 B) =
      ∑' w : (B 0 \ {[]} : Set (List α)), Phat q lstep 0 {ω | Zseg lstep rstep ω 1 = w} := by
  have := measure_Ev_succ_aux (q := q) (lstep := lstep) (rstep := rstep) hae 0 B
  rwa [Ev_zero, measure_univ, mul_one] at this

theorem measure_Ev_succ (hae : ∀ᵐ ω ∂(Phat q lstep 0), {n | ω ∈ Gs lstep rstep n}.Infinite)
    (k : ℕ) (B : ℕ → Set (List α)) :
    Phat q lstep 0 (Ev lstep rstep (k + 1) B) =
      Phat q lstep 0 (Ev lstep rstep 1 B) *
        Phat q lstep 0 (Ev lstep rstep k (fun i => B (i + 1))) := by
  rw [measure_Ev_succ_aux hae, measure_Ev_one hae]

/-- **I.i.d. segments, product form (`bg25:eq4.11`).** For all `k` and sets `B_i` of words,
`P̂₀(Z_1 ∈ B_0, …, Z_k ∈ B_{k-1}) = ∏_i P̂₀(Z_1 ∈ B_i)`. -/
theorem measure_Ev (hae : ∀ᵐ ω ∂(Phat q lstep 0), {n | ω ∈ Gs lstep rstep n}.Infinite)
    (k : ℕ) (B : ℕ → Set (List α)) :
    Phat q lstep 0 (Ev lstep rstep k B) =
      ∏ i ∈ Finset.range k, Phat q lstep 0 {ω | Zseg lstep rstep ω 1 ∈ B i} := by
  induction k generalizing B with
  | zero => simp [Ev_zero]
  | succ k ih =>
    rw [measure_Ev_succ hae, ih, Finset.prod_range_succ', mul_comm, Ev_one]

/-- **I.i.d. segments, word form.** For all words `w_1, …, w_k`,
`P̂₀(Z_1 = w_1, …, Z_k = w_k) = ∏_j P̂₀(Z_1 = w_j)`. -/
theorem measure_Zseg_words (hae : ∀ᵐ ω ∂(Phat q lstep 0), {n | ω ∈ Gs lstep rstep n}.Infinite)
    (k : ℕ) (w : ℕ → List α) :
    Phat q lstep 0 {ω | ∀ i < k, Zseg lstep rstep ω (i + 1) = w i} =
      ∏ i ∈ Finset.range k, Phat q lstep 0 {ω | Zseg lstep rstep ω 1 = w i} := by
  have := measure_Ev hae k (fun i => {w i})
  simpa [Ev] using this

theorem measure_Zseg_succ_mem (hae : ∀ᵐ ω ∂(Phat q lstep 0), {n | ω ∈ Gs lstep rstep n}.Infinite)
    (j : ℕ) (S : Set (List α)) :
    Phat q lstep 0 {ω | Zseg lstep rstep ω (j + 1) ∈ S} =
      Phat q lstep 0 {ω | Zseg lstep rstep ω 1 ∈ S} := by
  classical
  set B : ℕ → Set (List α) := fun i => if i = j then S else Set.univ with hB
  have hE : Ev lstep rstep (j + 1) B = {ω | Zseg lstep rstep ω (j + 1) ∈ S} := by
    ext ω
    simp only [Ev, Set.mem_ofPred_eq, hB]
    constructor
    · intro h; simpa using h j (by omega)
    · intro h i hi
      by_cases hij : i = j
      · subst hij; simpa using h
      · simp [hij]
  rw [← hE, measure_Ev hae, Finset.prod_eq_single j]
  · simp [hB]
  · intro i _ hij
    simp [hB, hij]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The segments are independent** (`bg25:eq4.11`), as an `iIndepFun` family
`j ↦ Z_{j+1}` valued in the discrete space of finite words. -/
theorem iIndepFun_Zseg (hae : ∀ᵐ ω ∂(Phat q lstep 0), {n | ω ∈ Gs lstep rstep n}.Infinite) :
    iIndepFun (m := fun _ => (⊤ : MeasurableSpace (List α)))
      (fun (j : ℕ) (ω : ℕ → α) => Zseg lstep rstep ω (j + 1)) (Phat q lstep 0) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  classical
  obtain ⟨N, hN⟩ := S.exists_nat_subset_range
  set B : ℕ → Set (List α) := fun i => if i ∈ S then sets i else Set.univ with hB
  have hE : Ev lstep rstep N B = ⋂ i ∈ S, (fun ω => Zseg lstep rstep ω (i + 1)) ⁻¹' sets i := by
    ext ω
    simp only [Ev, Set.mem_ofPred_eq, hB, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h i hi; simpa [hi] using h i (Finset.mem_range.1 (hN hi))
    · intro h i _
      by_cases hi : i ∈ S
      · simpa [hi] using h i hi
      · simp [hi]
  rw [← hE, measure_Ev hae, ← Finset.prod_subset hN]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hB, if_pos hi]
    exact (measure_Zseg_succ_mem hae i (sets i)).symm
  · intro i _ hi
    simp [hB, hi]

end Product

end BipolarBusemann.Internal.Quadrant.Regen
