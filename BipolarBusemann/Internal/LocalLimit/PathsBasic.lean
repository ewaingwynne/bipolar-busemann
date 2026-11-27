module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarBusemann.Frozen.Walk.partSum
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Infrastructure.Walk.FixedPath

/-!
# Walks along fixed step lists in the cone `ℤ²_{≥1}`

* `coneK` is the cone `ℤ²_{≥1}`; `listSum w` the total displacement of a list of steps and
  `StaysIn x w` that the walk started at `x` and following `w` stays in the cone
  (all partial positions `x + partSum w j`, `0 ≤ j ≤ |w|`).
* `StaysIn` is compatible with concatenation (`StaysIn.append`).
* `pathEvent x n y` is the event `x + S(n) = y, τ_x > n` for the walk `ZwalkN ζ` (the frozen
  one-sided walk), and `pathEvent_cyl`: the cylinder of a list that stays in the cone and ends at
  `y` is contained in it.
* **The cylinder lemma** `prod_le_lawN_pathEvent`: such a list has probability at least
  `∏ ν{wᵢ}`, and `pow_le_lawN_pathEvent`: at least `q ^ |w|` when each letter has mass `≥ q`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory BipolarBusemann.Infrastructure.Walk

namespace BipolarBusemann.Internal.LocalLimit

open BipolarBusemann

/-- The cone `ℤ²_{≥1}`. -/
def coneK : Set (ℤ × ℤ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2}

theorem mem_coneK {p : ℤ × ℤ} : p ∈ coneK ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 := Iff.rfl

/-- The total displacement of a list of steps. -/
def listSum (w : List Step) : ℤ × ℤ := (w.map Step.vec).sum

@[simp] theorem listSum_nil : listSum [] = 0 := rfl

@[simp] theorem listSum_cons (s : Step) (w : List Step) :
    listSum (s :: w) = s.vec + listSum w := by simp [listSum]

@[simp] theorem listSum_singleton (s : Step) : listSum [s] = s.vec := by simp [listSum]

@[simp] theorem listSum_append (u v : List Step) : listSum (u ++ v) = listSum u + listSum v := by
  simp [listSum]

theorem listSum_flatten (L : List (List Step)) : listSum L.flatten = (L.map listSum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem partSum_length_eq_listSum (w : List Step) : partSum w w.length = listSum w := by
  simp [partSum, listSum]

theorem partSum_zero_eq (w : List Step) : partSum w 0 = 0 := by simp [partSum]

theorem partSum_append_of_le (u v : List Step) {j : ℕ} (hj : j ≤ u.length) :
    partSum (u ++ v) j = partSum u j := by
  simp [partSum, List.take_append_of_le_length hj]

theorem partSum_append_add (u v : List Step) (j : ℕ) :
    partSum (u ++ v) (u.length + j) = listSum u + partSum v j := by
  rw [partSum, partSum, listSum, List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, List.map_append, List.sum_append]

theorem partSum_succ_eq (w : List Step) {j : ℕ} (hj : j < w.length) :
    partSum w (j + 1) = partSum w j + (w[j]).vec := by
  rw [partSum, partSum, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.sum_append]
  simp

/-- The walk started at `x` and following `w` stays in the cone. -/
def StaysIn (x : ℤ × ℤ) (w : List Step) : Prop := ∀ j, j ≤ w.length → x + partSum w j ∈ coneK

theorem StaysIn.start {x : ℤ × ℤ} {w : List Step} (h : StaysIn x w) : x ∈ coneK := by
  simpa [partSum_zero_eq] using h 0 (Nat.zero_le _)

theorem StaysIn.end {x : ℤ × ℤ} {w : List Step} (h : StaysIn x w) : x + listSum w ∈ coneK := by
  simpa [partSum_length_eq_listSum] using h w.length le_rfl

theorem staysIn_nil {x : ℤ × ℤ} (hx : x ∈ coneK) : StaysIn x [] := by
  intro j hj
  have : j = 0 := by simpa using hj
  subst this
  simpa [partSum_zero_eq] using hx

theorem StaysIn.append {x : ℤ × ℤ} {u v : List Step} (hu : StaysIn x u)
    (hv : StaysIn (x + listSum u) v) : StaysIn x (u ++ v) := by
  intro j hj
  by_cases hju : j ≤ u.length
  · rw [partSum_append_of_le u v hju]
    exact hu j hju
  · obtain ⟨i, rfl⟩ : ∃ i, j = u.length + i := ⟨j - u.length, by omega⟩
    rw [partSum_append_add, ← add_assoc]
    exact hv i (by simp at hj; omega)

theorem staysIn_append_iff {x : ℤ × ℤ} {u v : List Step} :
    StaysIn x (u ++ v) ↔ StaysIn x u ∧ StaysIn (x + listSum u) v := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · have := h j (by simp; omega)
      rwa [partSum_append_of_le u v hj] at this
    · have := h (u.length + i) (by simp; omega)
      rwa [partSum_append_add, ← add_assoc] at this
  · rintro ⟨h1, h2⟩
    exact h1.append h2

/-- Stay-in-cone for a repeated block: if each block restarted from `x + t • listSum b` stays
in the cone, so does the concatenation. -/
theorem staysIn_flatten_replicate {x : ℤ × ℤ} {b : List Step} {t : ℕ} (hx : x ∈ coneK)
    (h : ∀ i < t, StaysIn (x + i • listSum b) b) :
    StaysIn x (List.replicate t b).flatten := by
  induction t with
  | zero => simpa using staysIn_nil hx
  | succ t ih =>
    rw [List.replicate_succ', List.flatten_append]
    simp only [List.flatten_singleton]
    refine (ih fun i hi => h i (by omega)).append ?_
    have := h t (by omega)
    rwa [listSum_flatten, List.map_replicate, List.sum_replicate]

theorem listSum_flatten_replicate (t : ℕ) (b : List Step) :
    listSum (List.replicate t b).flatten = t • listSum b := by
  rw [listSum_flatten, List.map_replicate, List.sum_replicate]

/-! ### The frozen walk `ZwalkN` along a cylinder -/

theorem ZwalkN_eq_partSum {w : List Step} {ζ : ℕ → Step} (hζ : ζ ∈ fixedCyl w) :
    ∀ j, j ≤ w.length → ZwalkN ζ j = partSum w j := by
  rw [mem_fixedCyl_iff] at hζ
  intro j
  induction j with
  | zero => intro _; simp [ZwalkN, partSum]
  | succ j ih =>
    intro hj
    rw [partSum_succ_eq w (by omega), ← ih (by omega), ← hζ j (by omega)]
    simp [ZwalkN, Finset.sum_range_succ]

/-- Markov decomposition of the walk at time `s`: `S(s + j) = S(s) + S'(j)` for the shifted
increments. -/
theorem ZwalkN_add (ζ : ℕ → Step) (s j : ℕ) :
    ZwalkN ζ (s + j) = ZwalkN ζ s + ZwalkN (shiftN s ζ) j := by
  simp [ZwalkN, Finset.sum_range_add, shiftN]

/-- The event `x + S(n) = y` and `τ_x > n` for the frozen walk `ZwalkN`. -/
def pathEvent (x : ℤ × ℤ) (n : ℕ) (y : ℤ × ℤ) : Set (ℕ → Step) :=
  {ζ | x + ZwalkN ζ n = y ∧ ∀ j, j ≤ n → x + ZwalkN ζ j ∈ coneK}

theorem fixedCyl_subset_pathEvent {x y : ℤ × ℤ} {w : List Step} (hs : StaysIn x w)
    (hy : x + listSum w = y) : fixedCyl w ⊆ pathEvent x w.length y := by
  intro ζ hζ
  refine ⟨?_, fun j hj => ?_⟩
  · rw [ZwalkN_eq_partSum hζ _ le_rfl, partSum_length_eq_listSum, hy]
  · rw [ZwalkN_eq_partSum hζ j hj]
    exact hs j hj

theorem fixedCylAt_subset_pathEvent {x y : ℤ × ℤ} {w : List Step} (hs : StaysIn x w)
    (hy : x + listSum w = y) (off : ℕ) :
    fixedCylAt off w ⊆ {ζ | shiftN off ζ ∈ pathEvent x w.length y} :=
  fun _ hζ => fixedCyl_subset_pathEvent hs hy hζ

theorem measurableSet_pathEvent (x : ℤ × ℤ) (n : ℕ) (y : ℤ × ℤ) :
    MeasurableSet (pathEvent x n y) := by
  have hZ : ∀ j, Measurable fun ζ : ℕ → Step => ZwalkN ζ j := by
    intro j
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_from_top (f := Step.vec)).comp (measurable_pi_apply i)
  have h1 : MeasurableSet {ζ : ℕ → Step | x + ZwalkN ζ n = y} :=
    measurableSet_eq_fun (measurable_const.add (hZ n)) measurable_const
  have h2 : MeasurableSet {ζ : ℕ → Step | ∀ j, j ≤ n → x + ZwalkN ζ j ∈ coneK} := by
    have : {ζ : ℕ → Step | ∀ j, j ≤ n → x + ZwalkN ζ j ∈ coneK} =
        ⋂ j ∈ Finset.range (n + 1), (fun ζ : ℕ → Step => x + ZwalkN ζ j) ⁻¹' coneK := by
      ext ζ; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun j _ => (measurable_const.add (hZ j)) ?_
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  exact h1.inter h2

/-! ### The cylinder lemma -/

theorem lawN_eq (W : Weights) : W.lawN = Measure.infinitePi fun _ : ℕ => W.nu := rfl

/-- **Cylinder lemma.**  If a fixed list `w` keeps the walk from `x` in the cone and ends at `y`,
then `P[x + S(|w|) = y, τ_x > |w|] ≥ ∏ ν{wᵢ}`. -/
theorem prod_le_lawN_pathEvent (W : Weights) {x y : ℤ × ℤ} {w : List Step} (hs : StaysIn x w)
    (hy : x + listSum w = y) :
    (w.map W.nuMass).prod ≤ W.lawN (pathEvent x w.length y) := by
  have h := infinitePi_fixedCyl W.nu w
  rw [List.map_congr_left (fun s _ => Internal.Walk.nu_singleton W s)] at h
  calc (w.map W.nuMass).prod = W.lawN (fixedCyl w) := h.symm
    _ ≤ _ := measure_mono (fixedCyl_subset_pathEvent hs hy)

/-- The cylinder lemma with a uniform mass bound: `P ≥ q ^ |w|`. -/
theorem pow_le_lawN_pathEvent (W : Weights) {x y : ℤ × ℤ} {w : List Step} (hs : StaysIn x w)
    (hy : x + listSum w = y) (q : ℝ≥0∞) (hq : ∀ s ∈ w, q ≤ W.nuMass s) :
    q ^ w.length ≤ W.lawN (pathEvent x w.length y) := by
  refine le_trans ?_ (prod_le_lawN_pathEvent W hs hy)
  clear hs hy
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul' (hq a (by simp)) (ih fun b hb => hq b (by simp [hb]))

end BipolarBusemann.Internal.LocalLimit

end

end
