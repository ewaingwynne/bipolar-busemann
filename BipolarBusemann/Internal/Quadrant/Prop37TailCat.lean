/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Antitone

/-!
# Prop 3.7, tail triviality, step 1: concatenation of words (packet G6; S37.7)

`wordsCat z` is the infinite word `z 0 ++ z 1 ++ ⋯` (junk `east` if the total length is finite).

* `catLen z m = Σ_{j<m} |z j|`; `catLen_add`, `catLen_mono`.
* `wordsCat_shift`: `wordsCat (z ∘ (· + m)) = θ_{catLen z m} (wordsCat z)`.
* `wordsCat_seg`: if `T` is an unbounded strictly increasing sequence of times, `T 0 = 0`, then the
  concatenation of the segments `ζ|[T_j, T_{j+1})` is `ζ`.
* `measurable_wordsCat`: measurability, for the discrete σ-algebra on words.
-/

@[expose] public section

noncomputable section

open scoped Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

/-- Total length of the first `m` words. -/
def catLen (z : ℕ → List Step) (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, (z j).length

/-- The index of the word containing position `i` of the concatenation. -/
def catIdx (z : ℕ → List Step) (i : ℕ) : ℕ := sInf {j | i < catLen z (j + 1)}

/-- The concatenation `z 0 ++ z 1 ++ ⋯`, as an infinite sequence of steps. -/
def wordsCat (z : ℕ → List Step) (i : ℕ) : Step :=
  if ∃ j, i < catLen z (j + 1) then (z (catIdx z i)).getD (i - catLen z (catIdx z i)) Step.east
  else Step.east

theorem catLen_zero (z : ℕ → List Step) : catLen z 0 = 0 := by simp [catLen]

theorem catLen_succ (z : ℕ → List Step) (m : ℕ) : catLen z (m + 1) = catLen z m + (z m).length := by
  simp [catLen, Finset.sum_range_succ]

theorem catLen_mono (z : ℕ → List Step) {m n : ℕ} (h : m ≤ n) : catLen z m ≤ catLen z n := by
  unfold catLen
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem catLen_add (z : ℕ → List Step) (m n : ℕ) :
    catLen z (m + n) = catLen z m + catLen (fun j => z (j + m)) n := by
  induction n with
  | zero => simp [catLen_zero]
  | succ n ih =>
    rw [← add_assoc, catLen_succ, catLen_succ, ih, add_assoc]
    simp [add_comm]

theorem wordsCat_shift (z : ℕ → List Step) (m i : ℕ) :
    wordsCat (fun j => z (j + m)) i = wordsCat z (catLen z m + i) := by
  have hex : (∃ j, i < catLen (fun j => z (j + m)) (j + 1)) ↔ ∃ j, catLen z m + i < catLen z (j + 1) := by
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨m + j, ?_⟩
      rw [show m + j + 1 = m + (j + 1) by omega, catLen_add]
      omega
    · rintro ⟨j, hj⟩
      by_cases hjm : j < m
      · have := catLen_mono z (show j + 1 ≤ m by omega)
        omega
      · refine ⟨j - m, ?_⟩
        have := catLen_add z m (j - m + 1)
        rw [show m + (j - m + 1) = j + 1 by omega] at this
        omega
  by_cases h : ∃ j, i < catLen (fun j => z (j + m)) (j + 1)
  · have h' := hex.1 h
    have hidx : catIdx z (catLen z m + i) = m + catIdx (fun j => z (j + m)) i := by
      unfold catIdx
      apply le_antisymm
      · apply Nat.sInf_le
        have hm := Nat.sInf_mem (s := {j | i < catLen (fun j => z (j + m)) (j + 1)}) h
        simp only [Set.mem_setOf_eq] at hm ⊢
        rw [show m + sInf {j | i < catLen (fun j => z (j + m)) (j + 1)} + 1 =
          m + (sInf {j | i < catLen (fun j => z (j + m)) (j + 1)} + 1) by omega, catLen_add]
        omega
      · have hm := Nat.sInf_mem (s := {j | catLen z m + i < catLen z (j + 1)}) h'
        simp only [Set.mem_setOf_eq] at hm
        have hge : m ≤ sInf {j | catLen z m + i < catLen z (j + 1)} := by
          by_contra hlt
          have := catLen_mono z (show sInf {j | catLen z m + i < catLen z (j + 1)} + 1 ≤ m by omega)
          omega
        obtain ⟨j', hj'⟩ : ∃ j', sInf {j | catLen z m + i < catLen z (j + 1)} = m + j' :=
          ⟨sInf {j | catLen z m + i < catLen z (j + 1)} - m, by omega⟩
        rw [hj']
        have : j' ∈ {j | i < catLen (fun j => z (j + m)) (j + 1)} := by
          simp only [Set.mem_setOf_eq]
          rw [hj', show m + j' + 1 = m + (j' + 1) by omega, catLen_add] at hm
          omega
        have := Nat.sInf_le this
        omega
    unfold wordsCat
    rw [if_pos h, if_pos h', hidx, catLen_add, Nat.add_sub_add_left, Nat.add_comm m]
  · have h' : ¬ ∃ j, catLen z m + i < catLen z (j + 1) := fun h2 => h (hex.2 h2)
    unfold wordsCat
    rw [if_neg h, if_neg h']

theorem catLen_seg (ζ : ℕ → Step) (T : ℕ → ℕ) (hT : Monotone T) (h0 : T 0 = 0) (m : ℕ) :
    catLen (fun j => Regen.seg ζ (T j) (T (j + 1))) m = T m := by
  induction m with
  | zero => simp [catLen_zero, h0]
  | succ m ih =>
    rw [catLen_succ, ih, Regen.length_seg]
    have := hT (show m ≤ m + 1 by omega)
    omega

theorem wordsCat_seg (ζ : ℕ → Step) (T : ℕ → ℕ) (hT : StrictMono T) (h0 : T 0 = 0)
    (i : ℕ) : wordsCat (fun j => Regen.seg ζ (T j) (T (j + 1))) i = ζ i := by
  have hL := catLen_seg ζ T hT.monotone h0
  have hex : ∃ j, i < catLen (fun j => Regen.seg ζ (T j) (T (j + 1))) (j + 1) := by
    refine ⟨i, ?_⟩
    rw [hL (i + 1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self i) (hT.id_le (i + 1))
  unfold wordsCat
  rw [if_pos hex]
  set z := fun j => Regen.seg ζ (T j) (T (j + 1)) with hz
  set j0 := catIdx z i with hj0
  have hmem : i < catLen z (j0 + 1) := Nat.sInf_mem (s := {j | i < catLen z (j + 1)}) hex
  have hle : catLen z j0 ≤ i := by
    by_contra hlt
    push Not at hlt
    have hj : j0 ≠ 0 := by
      intro h; rw [h, catLen_zero] at hlt; omega
    obtain ⟨j1, hj1⟩ : ∃ j1, j0 = j1 + 1 := ⟨j0 - 1, by omega⟩
    have : j1 ∈ {j | i < catLen z (j + 1)} := by
      simp only [Set.mem_setOf_eq]; rw [← hj1]; exact hlt
    have h5 : catIdx z i ≤ j1 := Nat.sInf_le this
    omega
  rw [hL] at hmem hle
  rw [hL j0]
  have hlen : i - T j0 < (z j0).length := by
    simp only [hz, Regen.length_seg]; omega
  rw [List.getD_eq_getElem _ _ (by simpa [hz] using hlen)]
  simp only [hz, Regen.seg, List.getElem_map, List.getElem_range]
  congr 1
  omega

/-! ### Measurability -/

section Meas

local instance instMSWords : MeasurableSpace (List Step) := ⊤

local instance instDiscWords : DiscreteMeasurableSpace (List Step) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem measurable_catLen (m : ℕ) : Measurable fun z : ℕ → List Step => catLen z m := by
  unfold catLen
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_from_top (f := fun w : List Step => w.length)).comp (measurable_pi_apply j)

theorem measurable_catIdx (i : ℕ) : Measurable fun z : ℕ → List Step => catIdx z i := by
  unfold catIdx
  refine measurable_sInf_nat_set (P := fun j => {z : ℕ → List Step | i < catLen z (j + 1)}) fun j => ?_
  exact measurableSet_lt measurable_const (measurable_catLen (j + 1))

theorem measurable_wordsCat_apply (i : ℕ) : Measurable fun z : ℕ → List Step => wordsCat z i := by
  have hset : MeasurableSet {z : ℕ → List Step | ∃ j, i < catLen z (j + 1)} := by
    have : {z : ℕ → List Step | ∃ j, i < catLen z (j + 1)} = ⋃ j, {z | i < catLen z (j + 1)} := by
      ext z; simp
    rw [this]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (measurable_catLen (j + 1))
  unfold wordsCat
  refine Measurable.ite hset ?_ measurable_const
  refine measurable_comp_nat (g := fun j z => (z j).getD (i - catLen z j) Step.east) (measurable_catIdx i) ?_
  intro j
  have : Measurable fun z : ℕ → List Step => ((z j), catLen z j) :=
    (measurable_pi_apply j).prodMk (measurable_catLen j)
  exact (Measurable.of_discrete (f := fun p : List Step × ℕ => p.1.getD (i - p.2) Step.east)).comp this

theorem measurable_wordsCat : Measurable fun z : ℕ → List Step => wordsCat z :=
  measurable_pi_iff.2 measurable_wordsCat_apply

end Meas

end BipolarBusemann.Internal.Quadrant

end
