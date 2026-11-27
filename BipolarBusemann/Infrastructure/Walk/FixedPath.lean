module

public import Mathlib
public import BipolarBusemann.Infrastructure.Walk.IIDShift

/-!
# Cylinders of an i.i.d. sequence along a fixed list

For a probability measure `ν` on a countable measurable-singleton type `α` and
`P = Measure.infinitePi (fun _ : ℕ => ν)`, the cylinder `fixedCyl w` of a list `w` is the event that
the sequence starts with `w`, and `fixedCylAt off w` that `w` occurs at the positions
`off, off + 1, …`.  Its probability is `∏ ν {wᵢ}` (`infinitePi_fixedCyl`,
`infinitePi_fixedCylAt`).  Consequently a uniform lower bound `q ≤ ν {a}` on the letters of `w`
gives `q ^ w.length ≤ P (fixedCyl w)` (`pow_length_le_fixedCyl`).
-/

@[expose] public section

open MeasureTheory

namespace BipolarBusemann.Infrastructure.Walk

variable {α : Type*}

/-- The cylinder: the sequence starts with the list `w`. -/
def fixedCyl : List α → Set (ℕ → α)
  | [] => Set.univ
  | a :: w => {ζ | ζ 0 = a} ∩ shiftN 1 ⁻¹' fixedCyl w

/-- The cylinder: the list `w` occurs at the positions `off, off+1, …`. -/
def fixedCylAt (off : ℕ) (w : List α) : Set (ℕ → α) := shiftN off ⁻¹' fixedCyl w

theorem mem_fixedCyl_nil (ζ : ℕ → α) : ζ ∈ fixedCyl ([] : List α) := trivial

theorem mem_fixedCyl_cons {a : α} {w : List α} {ζ : ℕ → α} :
    ζ ∈ fixedCyl (a :: w) ↔ ζ 0 = a ∧ shiftN 1 ζ ∈ fixedCyl w := Iff.rfl

/-- Membership in the cylinder: coordinatewise equality. -/
theorem mem_fixedCyl_iff (w : List α) (ζ : ℕ → α) :
    ζ ∈ fixedCyl w ↔ ∀ i (h : i < w.length), ζ i = w[i] := by
  induction w generalizing ζ with
  | nil => simp [fixedCyl]
  | cons a w ih =>
    rw [mem_fixedCyl_cons, ih]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        have := h1 i (by simpa using hi)
        simpa [shiftN, Nat.add_comm] using this
    · intro h
      refine ⟨by have := h 0 (by simp); simpa using this, fun i hi => ?_⟩
      have := h (i + 1) (by simpa using hi)
      simpa [shiftN, Nat.add_comm] using this

theorem mem_fixedCylAt_iff (off : ℕ) (w : List α) (ζ : ℕ → α) :
    ζ ∈ fixedCylAt off w ↔ ∀ i (h : i < w.length), ζ (off + i) = w[i] := by
  rw [fixedCylAt, Set.mem_preimage, mem_fixedCyl_iff]
  rfl

theorem measurableSet_fixedCyl [MeasurableSpace α] [MeasurableSingletonClass α] (w : List α) :
    MeasurableSet (fixedCyl w) := by
  induction w with
  | nil => exact MeasurableSet.univ
  | cons a w ih =>
    exact (show MeasurableSet ((fun f : ℕ → α => f 0) ⁻¹' {a}) from
      (measurable_pi_apply 0) (measurableSet_singleton a)).inter
      ((measurable_shiftN 1) ih)

theorem measurableSet_fixedCylAt [MeasurableSpace α] [MeasurableSingletonClass α] (off : ℕ)
    (w : List α) :
    MeasurableSet (fixedCylAt off w) :=
  (measurable_shiftN off) (measurableSet_fixedCyl w)

/-- The probability of a cylinder is the product of the letter probabilities. -/
theorem infinitePi_fixedCyl [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α)
    [IsProbabilityMeasure ν] (w : List α) :
    (Measure.infinitePi fun _ : ℕ => ν) (fixedCyl w) = (w.map fun a => ν {a}).prod := by
  induction w with
  | nil => simp [fixedCyl]
  | cons a w ih =>
    have hdep : DepsBelow 1 {ζ : ℕ → α | ζ 0 = a} := by
      intro ω ω' h
      simp [h 0 (by norm_num)]
    have hm : MeasurableSet {ζ : ℕ → α | ζ 0 = a} :=
      show MeasurableSet ((fun f : ℕ → α => f 0) ⁻¹' {a}) from
        (measurable_pi_apply 0) (measurableSet_singleton a)
    have h0 : (Measure.infinitePi fun _ : ℕ => ν) {ζ : ℕ → α | ζ 0 = a} = ν {a} := by
      have := Measure.infinitePi_pi (μ := fun _ : ℕ => ν) (s := ({0} : Finset ℕ))
        (t := fun _ => ({a} : Set α)) (fun _ _ => measurableSet_singleton a)
      simpa [Set.pi] using this
    have key := prob_inter_shiftN ν hdep hm a (measurableSet_fixedCyl w)
    rw [fixedCyl]
    rw [key, h0, ih, List.map_cons, List.prod_cons]

theorem infinitePi_fixedCylAt [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α)
    [IsProbabilityMeasure ν] (off : ℕ) (w : List α) :
    (Measure.infinitePi fun _ : ℕ => ν) (fixedCylAt off w) = (w.map fun a => ν {a}).prod := by
  rw [fixedCylAt, (measurePreserving_shiftN ν off).measure_preimage
    (measurableSet_fixedCyl w).nullMeasurableSet, infinitePi_fixedCyl]

/-- A uniform lower bound on the letter probabilities gives `q ^ length ≤ P(cylinder)`. -/
theorem pow_length_le_fixedCyl [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α)
    [IsProbabilityMeasure ν] (q : ENNReal) (w : List α) (hw : ∀ a ∈ w, q ≤ ν {a}) :
    q ^ w.length ≤ (Measure.infinitePi fun _ : ℕ => ν) (fixedCyl w) := by
  rw [infinitePi_fixedCyl]
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul' (hw a (by simp)) (ih fun b hb => hw b (by simp [hb]))

theorem pow_length_le_fixedCylAt [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α)
    [IsProbabilityMeasure ν] (q : ENNReal) (off : ℕ) (w : List α) (hw : ∀ a ∈ w, q ≤ ν {a}) :
    q ^ w.length ≤ (Measure.infinitePi fun _ : ℕ => ν) (fixedCylAt off w) := by
  rw [fixedCylAt, (measurePreserving_shiftN ν off).measure_preimage
    (measurableSet_fixedCyl w).nullMeasurableSet]
  exact pow_length_le_fixedCyl ν q w hw

theorem depsBelow_fixedCyl (w : List α) {s : ℕ} (hs : w.length ≤ s) :
    DepsBelow s (fixedCyl w) := by
  intro ω ω' h
  rw [mem_fixedCyl_iff, mem_fixedCyl_iff]
  constructor <;> intro H i hi
  · rw [← h i (by omega)]; exact H i hi
  · rw [h i (by omega)]; exact H i hi

/-- Two cylinders at disjoint position ranges (`w₁` at `0`, `w₂` at `s ≥ |w₁|`) are independent. -/
theorem infinitePi_fixedCyl_inter_fixedCylAt [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (a : α) (w₁ w₂ : List α) {s : ℕ}
    (hs : w₁.length ≤ s) :
    (Measure.infinitePi fun _ : ℕ => ν) (fixedCyl w₁ ∩ fixedCylAt s w₂) =
      (w₁.map fun x => ν {x}).prod * (w₂.map fun x => ν {x}).prod := by
  have := prob_inter_shiftN ν (depsBelow_fixedCyl w₁ hs) (measurableSet_fixedCyl w₁) a
    (measurableSet_fixedCyl w₂)
  rw [infinitePi_fixedCyl, infinitePi_fixedCyl] at this
  exact this

theorem pow_length_mul_le_fixedCyl_inter [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (a : α) (q : ENNReal) (w₁ w₂ : List α) {s : ℕ}
    (hs : w₁.length ≤ s) (h₁ : ∀ x ∈ w₁, q ≤ ν {x}) (h₂ : ∀ x ∈ w₂, q ≤ ν {x}) :
    q ^ (w₁.length + w₂.length) ≤
      (Measure.infinitePi fun _ : ℕ => ν) (fixedCyl w₁ ∩ fixedCylAt s w₂) := by
  rw [infinitePi_fixedCyl_inter_fixedCylAt ν a w₁ w₂ hs, pow_add]
  have e1 := pow_length_le_fixedCyl ν q w₁ h₁
  have e2 := pow_length_le_fixedCyl ν q w₂ h₂
  rw [infinitePi_fixedCyl] at e1 e2
  exact mul_le_mul' e1 e2

end BipolarBusemann.Infrastructure.Walk

end
