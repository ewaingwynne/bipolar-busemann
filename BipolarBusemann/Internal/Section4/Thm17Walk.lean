module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.PathsBasic
public import BipolarBusemann.Internal.Quadrant.BeadLaw
public import BipolarBusemann.Internal.Quadrant.BeadWeight
public import BipolarBusemann.Internal.Quadrant.BeadCone

/-!
# `thm_1_7_iv`: the walk of the single-face bead (packet B10b, S17.5)

For `a, b ≥ 1` the word `w_{a,b} = east^{b-1}, face (b-1) (a-1), east^{a-1}` is a cone walk for `(n, ℓ, r) = (a + b, a, b)`
(it builds the single face `(a, b)`), and `u_{a,b} = w_{a,b} ++ [east]`.  The quadrant law of `{cyl u_{a,b}} ∩ B_{a+b}` is
`ν(east)^{a+b-1} ν(face (b-1) (a-1)) = c^{a+b} ω_{a,b}`, positive when `ω_{a,b} ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory
open BipolarBusemann.Internal.LocalLimit
open scoped ENNReal NNReal

/-- The word `east^{b-1}, face (b-1) (a-1), east^{a-1}`. -/
def t17W (a b : ℕ) : List Step :=
  List.replicate (b - 1) Step.east ++ Step.face (b - 1) (a - 1) :: List.replicate (a - 1) Step.east

/-- The word `t17W a b` followed by the east step at the cut time. -/
def t17U (a b : ℕ) : List Step := t17W a b ++ [Step.east]

theorem t17W_length {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : (t17W a b).length + 1 = a + b := by
  simp only [t17W, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem t17U_length {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : (t17U a b).length = a + b := by
  simp only [t17U, List.length_append, List.length_singleton]
  have := t17W_length ha hb
  omega

theorem partSum_replicate_east {t j : ℕ} (hj : j ≤ t) :
    partSum (List.replicate t Step.east) j = ((j : ℤ), -(j : ℤ)) := by
  simp [partSum, List.take_replicate, min_eq_left hj, List.map_replicate,
    List.sum_replicate, Step.vec]

theorem t17W_partSum_left {a b j : ℕ} (hj : j ≤ b - 1) :
    partSum (t17W a b) j = ((j : ℤ), -(j : ℤ)) := by
  unfold t17W
  rw [partSum_append_of_le _ _ (by simpa using hj), partSum_replicate_east hj]

theorem t17W_partSum_right {a b i : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : i ≤ a - 1) :
    partSum (t17W a b) (b + i) = ((i : ℤ), (a : ℤ) - b - i) := by
  have e : t17W a b = List.replicate (b - 1) Step.east ++
      ([Step.face (b - 1) (a - 1)] ++ List.replicate (a - 1) Step.east) := rfl
  have h1 : b + i = (List.replicate (b - 1) Step.east).length + (([Step.face (b - 1) (a - 1)]).length + i) := by
    simp only [List.length_replicate, List.length_cons, List.length_nil]
    omega
  have h2 : listSum (List.replicate (b - 1) Step.east) = (((b - 1 : ℕ) : ℤ), -((b - 1 : ℕ) : ℤ)) := by
    rw [← partSum_length_eq_listSum, List.length_replicate]
    exact partSum_replicate_east le_rfl
  rw [e, h1, partSum_append_add, partSum_append_add, h2, listSum_singleton,
    partSum_replicate_east hi]
  have hb' : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
  have ha' : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by
    omega
  ext
  · simp [Step.vec, hb']
    ring
  · simp [Step.vec, hb', ha']
    ring

theorem t17W_partSum_cases {a b j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : j ≤ (t17W a b).length) :
    (j ≤ b - 1 ∧ partSum (t17W a b) j = ((j : ℤ), -(j : ℤ))) ∨
      (b ≤ j ∧ partSum (t17W a b) j = (((j - b : ℕ) : ℤ), (a : ℤ) - j)) := by
  have hl := t17W_length ha hb
  by_cases h : j ≤ b - 1
  · exact Or.inl ⟨h, t17W_partSum_left h⟩
  · right
    refine ⟨by omega, ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = b + i := ⟨j - b, by omega⟩
    rw [t17W_partSum_right ha hb (by omega)]
    have : b + i - b = i := by omega
    rw [this]
    ext
    · rfl
    · simp only
      push_cast
      ring

theorem t17W_cone {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : IsConeWalk (a + b) a b (t17W a b) := by
  have hl := t17W_length ha hb
  refine ⟨hl, ?_, fun j hj => ?_⟩
  · have h := t17W_partSum_right (a := a) (b := b) (i := a - 1) ha hb le_rfl
    have e : b + (a - 1) = (t17W a b).length := by omega
    rw [e] at h
    rw [h]
    ext
    · simp only
      omega
    · simp only
      omega
  · rcases t17W_partSum_cases ha hb hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      simp only
      omega
    · rw [h2]
      simp only
      omega

theorem t17U_partSum_nonneg {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ j ≤ (t17U a b).length, 0 ≤ (partSum (t17U a b) j).1 := by
  intro j hj
  have hl := t17W_length ha hb
  unfold t17U at hj ⊢
  rw [List.length_append, List.length_singleton] at hj
  by_cases h : j ≤ (t17W a b).length
  · rw [partSum_append_of_le _ _ h]
    exact ((t17W_cone ha hb).2.2 j h).1
  · have : j = (t17W a b).length + 1 := by omega
    rw [this, partSum_append_singleton]
    have h1 := (t17W_cone ha hb).2.1
    rw [h1]
    simp only [Prod.fst_add]
    have : Step.east.vec.1 = 1 := rfl
    omega

/-- The cylinder event of `t17U a b`. -/
def t17Cyl (a b : ℕ) : Set (ℕ → Step) := {ζ | ∀ i (h : i < (t17U a b).length), ζ i = (t17U a b)[i]}

theorem t17_quadA {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl a b) :
    ζ ∈ quadA (a + b) :=
  quadA_of_cone_cyl (t17W_cone ha hb) hζ

/-- **The single-face bead has positive probability.**  For a quadrant law `μ` and `ω_{a,b} ≠ 0`, the event
`{ζ ∈ cyl u_{a,b}} ∩ B_{a+b}` has positive probability. -/
theorem t17_prob_pos (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) (a b : ℕ+)
    (hω : W.ω a b ≠ 0) : 0 < μ (t17Cyl a b ∩ quadB (a + b)) := by
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hb : 1 ≤ (b : ℕ) := b.pos
  have h := quadrantLaw_cyl_inter_quadB' W hμ (t17U a b) (t17U_partSum_nonneg ha hb) (n := (a : ℕ) + b)
    (t17U_length ha hb)
  change μ (t17Cyl a b ∩ quadB ((a : ℕ) + b)) = _ at h
  rw [h]
  refine pos_iff_ne_zero.2 (List.prod_ne_zero ?_)
  simp only [List.mem_map, not_exists, not_and]
  intro s hs
  have hs' : s = Step.east ∨ s = Step.face ((b : ℕ) - 1) ((a : ℕ) - 1) := by
    simp only [t17U, t17W, List.mem_append, List.mem_cons, List.mem_replicate] at hs
    aesop
  rcases hs' with rfl | rfl
  · rw [nu_east_eq]
    exact (BipolarBusemann.Internal.Walk.c_pos W).ne'
  · intro hz
    have := nu_facePair_eq W (a, b)
    simp only at this
    rw [this] at hz
    rcases mul_eq_zero.1 hz with h0 | h0
    · exact (BipolarBusemann.Internal.Walk.c_pos W).ne' h0
    · exact hω (by exact_mod_cast h0)

end BipolarBusemann.Internal.Section4

end
