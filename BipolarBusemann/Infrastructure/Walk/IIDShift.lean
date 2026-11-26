/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
Vendored from the author's directed-distance-ust project (file Infrastructure/Walk, commit 49cf5c9);
only the namespace and module paths were changed. See PROVENANCE.md.
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Independence of the past and the shifted future of an i.i.d. sequence

For `P = Measure.infinitePi (fun _ : ℕ => ν)` on `ℕ → α` and a deterministic time `m`, the shifted
sequence `ω ↦ (ω (m + i))ᵢ` has law `P` again, and it is independent of every event depending only on
the first `m` coordinates.  This is the Markov property at deterministic times.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk

variable {α : Type*} [MeasurableSpace α]

/-- The shift `θ_m` of a sequence: `(θ_m ω) i = ω (m + i)`. -/
def shiftN (m : ℕ) (ω : ℕ → α) : ℕ → α := fun i => ω (m + i)

/-- An event depends only on the first `m` coordinates. -/
def DepsBelow (m : ℕ) (A : Set (ℕ → α)) : Prop :=
  ∀ ω ω' : ℕ → α, (∀ i < m, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

theorem measurable_shiftN (m : ℕ) : Measurable (shiftN (α := α) m) :=
  Measurable.of_eval fun i => measurable_pi_apply (m + i)

/-- The shift preserves the i.i.d. law. -/
theorem measurePreserving_shiftN (ν : Measure α) [IsProbabilityMeasure ν] (m : ℕ) :
    MeasurePreserving (shiftN (α := α) m) (Measure.infinitePi fun _ : ℕ => ν)
      (Measure.infinitePi fun _ : ℕ => ν) := by
  refine ⟨measurable_shiftN m, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_shiftN m) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have : shiftN (α := α) m ⁻¹' (Set.pi (↑s) t) =
      Set.pi (↑(s.image (fun i => m + i))) (fun j => t (j - m)) := by
    ext ω
    simp only [shiftN, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      rw [Nat.add_sub_cancel_left]; exact h i hi
    · intro h i hi
      have := h (m + i) ⟨i, hi, rfl⟩
      rwa [Nat.add_sub_cancel_left] at this
  rw [this, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_image]
  · exact Finset.prod_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
  · intro i _ j _ h; simpa using h

/-- Extend a finite prefix by a default value. -/
def extendPrefix (a : α) (m : ℕ) (f : Fin m → α) : ℕ → α :=
  fun i => if h : i < m then f ⟨i, h⟩ else a

/-- The prefix of the first `m` coordinates. -/
def prefixFn (m : ℕ) (ω : ℕ → α) : Fin m → α := fun i => ω i

theorem measurable_extendPrefix (a : α) (m : ℕ) : Measurable (extendPrefix a m) := by
  refine Measurable.of_eval fun i => ?_
  unfold extendPrefix
  by_cases h : i < m
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

omit [MeasurableSpace α] in
theorem DepsBelow.eq_preimage {m : ℕ} {A : Set (ℕ → α)} (hA : DepsBelow m A) (a : α) :
    A = prefixFn m ⁻¹' (extendPrefix a m ⁻¹' A) := by
  ext ω
  simp only [Set.mem_preimage]
  apply hA
  intro i hi
  simp [extendPrefix, prefixFn, hi]

/-- Independence of the past and the shifted future. -/
theorem prob_inter_shiftN (ν : Measure α) [IsProbabilityMeasure ν] {m : ℕ} {A B : Set (ℕ → α)}
    (hA : DepsBelow m A) (hAm : MeasurableSet A) (a : α) (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℕ => ν) (A ∩ shiftN m ⁻¹' B) =
      (Measure.infinitePi fun _ : ℕ => ν) A * (Measure.infinitePi fun _ : ℕ => ν) B := by
  set P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => ν with hP
  let mi : ℕ → MeasurableSpace (ℕ → α) := fun i => MeasurableSpace.comap (fun ω => ω i) inferInstance
  have hind : iIndep mi P := by
    have := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => (id : α → α))
      (fun _ => measurable_id)
    exact this
  have hle : ∀ i, mi i ≤ (inferInstance : MeasurableSpace (ℕ → α)) :=
    fun i => (measurable_pi_apply i).comap_le
  have hdisj : Disjoint (Set.Iio m) (Set.Ici m) := Set.Iio_disjoint_Ici le_rfl
  have hI := indep_iSup_of_disjoint hle hind hdisj
  rw [Indep_iff] at hI
  have hAm' : MeasurableSet[⨆ i ∈ Set.Iio m, mi i] A := by
    have hpre : Measurable[⨆ i ∈ Set.Iio m, mi i] (prefixFn (α := α) m) := by
      refine @Measurable.of_eval _ _ _ (⨆ i ∈ Set.Iio m, mi i) _ _ fun i => ?_
      have : mi i ≤ ⨆ i ∈ Set.Iio m, mi i :=
        le_iSup₂_of_le (i : ℕ) (by simp) le_rfl
      exact (comap_measurable (fun ω : ℕ → α => ω i)).mono this le_rfl
    rw [hA.eq_preimage a]
    exact hpre (hAm.preimage (measurable_extendPrefix a m))
  have hBm : MeasurableSet[⨆ i ∈ Set.Ici m, mi i] (shiftN m ⁻¹' B) := by
    have hsh : Measurable[⨆ i ∈ Set.Ici m, mi i] (shiftN (α := α) m) := by
      refine @Measurable.of_eval _ _ _ (⨆ i ∈ Set.Ici m, mi i) _ _ fun i => ?_
      have : mi (m + i) ≤ ⨆ i ∈ Set.Ici m, mi i :=
        le_iSup₂_of_le (m + i) (by simp) le_rfl
      exact (comap_measurable (fun ω : ℕ → α => ω (m + i))).mono this le_rfl
    exact hsh hB
  have h1 := hI A (shiftN m ⁻¹' B) hAm' hBm
  have h2 := (measurePreserving_shiftN ν m).measure_preimage hB.nullMeasurableSet
  rw [h1, h2]

omit [MeasurableSpace α] in
theorem DepsBelow.measurableSet_of_finite [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {m : ℕ} {A : Set (ℕ → α)} (hA : DepsBelow m A) (a : α) :
    MeasurableSet A := by
  rw [hA.eq_preimage a]
  have hf : MeasurableSet (extendPrefix a m ⁻¹' A) := (Set.toFinite _).measurableSet
  exact hf.preimage (Measurable.of_eval fun i => measurable_pi_apply _)

end BipolarBusemann.Infrastructure.Walk
