/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Trajectory

/-!
# Uniqueness of a law with given cylinder values; the combined `∃!` form of (3.4) (HT1b)

Prefix cylinders `{ω | ω i = u i, i < n}` form a π-system generating the product σ-algebra of
`ℕ → α` (`α` countable with measurable singletons), so a probability measure on `ℕ → α` is determined
by its values on them.  Together with `Phat_cyl` this gives `existsUnique_prefixDens`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

theorem measurableSet_cyl (n : ℕ) (u : ℕ → α) : MeasurableSet (cyl n u) := by
  have : cyl n u = ⋂ i ∈ Finset.range n, {ω : ℕ → α | ω i = u i} := by
    ext ω; simp [cyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    (measurable_pi_apply (X := fun _ : ℕ => α) i) (measurableSet_singleton (u i))

theorem isPiSystem_cyl : IsPiSystem {s : Set (ℕ → α) | ∃ n u, s = cyl n u} := by
  rintro _ ⟨n, u, rfl⟩ _ ⟨m, v, rfl⟩ ⟨ω, hωu, hωv⟩
  rcases le_total n m with h | h
  · refine ⟨m, v, ?_⟩
    ext η
    simp only [Set.mem_inter_iff, cyl, Set.mem_ofPred_eq] at hωu hωv ⊢
    constructor
    · exact fun h' => h'.2
    · intro hη
      refine ⟨fun i hi => ?_, hη⟩
      rw [hη i (by omega), ← hωv i (by omega), hωu i hi]
  · refine ⟨n, u, ?_⟩
    ext η
    simp only [Set.mem_inter_iff, cyl, Set.mem_ofPred_eq] at hωu hωv ⊢
    constructor
    · exact fun h' => h'.1
    · intro hη
      refine ⟨hη, fun i hi => ?_⟩
      rw [hη i (by omega), ← hωu i (by omega), hωv i hi]

/-- Extend a finite word by a default letter. -/
def extWord [Nonempty α] {n : ℕ} (w : Fin n → α) : ℕ → α :=
  fun i => if h : i < n then w ⟨i, h⟩ else Classical.arbitrary α

theorem extWord_apply [Nonempty α] {n : ℕ} (w : Fin n → α) (i : Fin n) : extWord w i = w i := by
  simp [extWord, i.2]

theorem generateFrom_cyl [Nonempty α] :
    (inferInstance : MeasurableSpace (ℕ → α)) =
      MeasurableSpace.generateFrom {s : Set (ℕ → α) | ∃ n u, s = cyl n u} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have hid : @Measurable (ℕ → α) (ℕ → α) (MeasurableSpace.generateFrom
        {s : Set (ℕ → α) | ∃ n u, s = cyl n u}) _ id := by
      refine (@measurable_pi_iff (ℕ → α) ℕ (fun _ => α) (MeasurableSpace.generateFrom
        {s : Set (ℕ → α) | ∃ n u, s = cyl n u}) _ id).2 fun a => ?_
      refine @measurable_to_countable' α (ℕ → α) _ _ (MeasurableSpace.generateFrom
        {s : Set (ℕ → α) | ∃ n u, s = cyl n u}) (fun ω => ω a) fun s => ?_
      have : (fun ω : ℕ → α => ω a) ⁻¹' {s} = ⋃ v : {v : Fin (a + 1) → α // v (Fin.last a) = s},
          cyl (a + 1) (extWord v.1) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
        constructor
        · intro h
          refine ⟨⟨fun i => ω i, by simpa using h⟩, ?_⟩
          intro i hi
          exact (extWord_apply (fun j : Fin (a + 1) => ω j) ⟨i, hi⟩).symm
        · rintro ⟨⟨v, hs⟩, hv⟩
          have := hv a (Nat.lt_succ_self a)
          rw [this]
          have := extWord_apply v (Fin.last a)
          simpa [hs] using this
      rw [this]
      exact MeasurableSet.iUnion fun v =>
        MeasurableSpace.measurableSet_generateFrom ⟨_, _, rfl⟩
    exact fun s hs => hid hs
  · rintro _ ⟨n, u, rfl⟩
    exact measurableSet_cyl n u

/-- A finite measure on `ℕ → α` is determined by its values on prefix cylinders (given the total
mass). -/
theorem ext_of_cyl_finite [Nonempty α] {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (h : ∀ n u, μ (cyl n u) = ν (cyl n u)) (huniv : μ Set.univ = ν Set.univ) : μ = ν :=
  ext_of_generate_finite _ generateFrom_cyl isPiSystem_cyl
    (by rintro _ ⟨n, u, rfl⟩; exact h n u) huniv

/-- A probability measure on `ℕ → α` is determined by its values on prefix cylinders. -/
theorem ext_of_cyl [Nonempty α] {μ ν : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ n u, μ (cyl n u) = ν (cyl n u)) : μ = ν :=
  ext_of_generate_finite _ generateFrom_cyl isPiSystem_cyl
    (by rintro _ ⟨n, u, rfl⟩; exact h n u) (by simp)

variable {q : Measure α} {lstep : α → ℤ}

/-- Partial sums `L_j(w) = ∑_{i < j} lstep (w i)` of a finite word, `j ≤ n`. -/
def wordSum (lstep : α → ℤ) {n : ℕ} (j : ℕ) (w : Fin n → α) : ℤ :=
  ∑ i : Fin n, if (i : ℕ) < j then lstep (w i) else 0

/-- The word cylinder `{ω | ω i = w i, i < n}`. -/
def cylW {n : ℕ} (w : Fin n → α) : Set (ℕ → α) := {ω | ∀ i : Fin n, ω i = w i}

/-- The prefix density `(∏ q{w_i}) · U(x + L_n) / U(x) · 1{x + L_j ≥ 0, j ≤ n}` of a word. -/
def wordDens (q : Measure α) (lstep : α → ℤ) (x : ℕ) {n : ℕ} (w : Fin n → α) : ℝ≥0∞ :=
  (∏ i : Fin n, q {w i}) *
    if ∀ j ≤ n, 0 ≤ (x : ℤ) + wordSum lstep j w then
      ENNReal.ofReal (renewalU (q.map lstep) ((x : ℤ) + wordSum lstep n w).toNat /
        renewalU (q.map lstep) x)
    else 0

theorem Lsum_eq_wordSum {n j : ℕ} (hj : j ≤ n) (u : ℕ → α) :
    Lsum lstep j u = wordSum lstep j (fun i : Fin n => u i) := by
  unfold wordSum Lsum
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then lstep (u i) else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega

theorem prefixDens_eq_wordDens (x n : ℕ) (u : ℕ → α) :
    prefixDens q lstep x n u = wordDens q lstep x (fun i : Fin n => u i) := by
  unfold prefixDens wordDens
  rw [Fin.prod_univ_eq_prod_range (fun i => q {u i}) n]
  have h1 : ∀ j ≤ n, Lsum lstep j u = wordSum lstep j (fun i : Fin n => u i) :=
    fun j hj => Lsum_eq_wordSum hj u
  simp only [h1 n le_rfl]
  congr 2
  apply propext
  exact forall_congr' fun j => imp_congr_right fun hj => by rw [h1 j hj]

theorem cylW_eq_cyl {n : ℕ} (u : ℕ → α) : cylW (fun i : Fin n => u i) = cyl n u := by
  ext ω
  simp only [cylW, cyl, Set.mem_ofPred_eq]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- **HT1b (word form).** The prefix density (3.4) for every word `w : Fin n → α`. -/
theorem Phat_cylW (x : ℕ) {n : ℕ} (w : Fin n → α) :
    Phat q lstep x (cylW w) = wordDens q lstep x w := by
  haveI : Nonempty α := nonempty_of_isProbabilityMeasure q
  have : w = fun i : Fin n => extWord w i := funext fun i => (extWord_apply w i).symm
  conv_lhs => rw [this]
  rw [cylW_eq_cyl, Phat_cyl, prefixDens_eq_wordDens, ← this]

/-- **HT1b (∃! form, word cylinders).** `P̂ₓ` is the unique probability measure on `ℕ → α` with the
prefix densities (3.4) on all word cylinders. -/
theorem existsUnique_wordDens (x : ℕ) :
    ∃! μ : Measure (ℕ → α), IsProbabilityMeasure μ ∧
      ∀ (n : ℕ) (w : Fin n → α), μ (cylW w) = wordDens q lstep x w := by
  haveI : Nonempty α := nonempty_of_isProbabilityMeasure q
  refine ⟨Phat q lstep x, ⟨inferInstance, fun n w => Phat_cylW x w⟩, ?_⟩
  rintro ν ⟨hν, h⟩
  haveI := hν
  refine ext_of_cyl fun n u => ?_
  rw [← cylW_eq_cyl, h n, Phat_cylW]

end

end BipolarBusemann.Infrastructure.Walk.CondWalk
