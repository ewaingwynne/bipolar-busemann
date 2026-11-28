/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Cond
public import BipolarBusemann.Internal.Quadrant.BeadCone
public import BipolarBusemann.Internal.Quadrant.BeadAssemble

/-!
# Prop 3.7, step 5: admissible past words are cone walks followed by an east step (packet G5; S37.4)

For `u ≠ []` with `PastOKw k u`, `Lok u` and `Ẑ(u) = (ℓ, -r)` (`ℓ, r ≥ 1`) one has `u = w ++ [east]`
with `w` a cone walk of `M_{|u|, ℓ, r}` (`cone_of_pastWord`), and conversely
(`pastWord_of_cone`, for `r ≤ k`).  Together with Theorem 2.5 this identifies the admissible past
words of endpoint `(ℓ, -r)` with the classes of `M_{ℓ,r}` (see `Prop37Boltz`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk

theorem wordSeq_of_lt {u : List Step} {i : ℕ} (h : i < u.length) : wordSeq u i = u[i] := by
  rw [wordSeq, List.getD_eq_getElem _ _ h]

theorem range_map_wordSeq (u : List Step) : (List.range u.length).map (wordSeq u) = u := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact wordSeq_of_lt h2

theorem ZwalkN_wordSeq_le (u : List Step) {j : ℕ} (hj : j ≤ u.length) :
    ZwalkN (wordSeq u) j = partSum u j := by
  rw [← partSum_range (wordSeq u) u.length j hj, range_map_wordSeq]

theorem shiftN_wordSeq (u : List Step) : shiftN u.length (wordSeq u) = fun _ => Step.east := by
  funext i
  simp [shiftN, wordSeq]

theorem ZwalkN_const_east (i : ℕ) : ZwalkN (fun _ : ℕ => Step.east) i = ((i : ℤ), -(i : ℤ)) := by
  induction i with
  | zero => rw [ZwalkN_zero']; simp
  | succ i ih =>
    rw [ZwalkN_succ, ih]
    simp only [Step.vec]
    ext <;> simp <;> ring

theorem L_nonneg_wordSeq {u : List Step} (hu : Lok u) : ∀ j, 0 ≤ (ZwalkN (wordSeq u) j).1 := by
  intro j
  by_cases hj : j ≤ u.length
  · rw [ZwalkN_wordSeq_le u hj]; exact hu j hj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show u.length ≤ j by omega)
    rw [ZwalkN_add_shiftN, shiftN_wordSeq, ZwalkN_const_east, ZwalkN_wordSeq_le u le_rfl]
    have := hu u.length le_rfl
    simp only [Prod.fst_add]
    omega

theorem wordVec_eq_partSum (u : List Step) : wordVec u = partSum u u.length := by
  simp [partSum, wordVec]

/-- An admissible past word of endpoint `(ℓ, -r)` is a cone walk followed by an east step. -/
theorem cone_of_pastWord {k ℓ r : ℕ} {u : List Step} (hne : u ≠ []) (hP : PastOKw k u) (hl : Lok u)
    (hz : wordVec u = ((ℓ : ℤ), -(r : ℤ))) :
    ∃ w, u = w ++ [Step.east] ∧ IsConeWalk u.length ℓ r w := by
  obtain ⟨m, hm⟩ : ∃ m, u.length = m + 1 := ⟨u.length - 1, by
    have := List.length_pos_iff.2 hne; omega⟩
  have hA : wordSeq u ∈ quadA u.length := by
    rcases hP.1 with h0 | h0
    · exact absurd (List.length_eq_zero_iff.1 h0) hne
    · exact h0.2
  have hz' := step_east_of_quadA (n := u.length) (by omega) hA
  have hL := L_nonneg_wordSeq hl
  rw [hm] at hA hz'
  have hcone := isConeWalk_of_quadA hL hA (by simpa using hz')
  have hZ : ZwalkN (wordSeq u) u.length = ((ℓ : ℤ), -(r : ℤ)) := by
    rw [ZwalkN_wordSeq_le u le_rfl, ← wordVec_eq_partSum]; exact hz
  have hZm : ZwalkN (wordSeq u) (m + 1) = ZwalkN (wordSeq u) m + (1, -1) :=
    ZwalkN_succ_east (by simpa using hz')
  rw [hm] at hZ
  rw [hZm] at hZ
  have e1 : (ZwalkN (wordSeq u) m).1 + 1 = ℓ := by
    have := congrArg Prod.fst hZ; simp at this; omega
  have e2 : 1 - (ZwalkN (wordSeq u) m).2 = r := by
    have := congrArg Prod.snd hZ; simp at this; omega
  rw [e1, e2] at hcone
  simp only [Int.toNat_natCast] at hcone
  refine ⟨(List.range m).map (wordSeq u), ?_, by rw [hm]; exact hcone⟩
  have hu : u = (List.range u.length).map (wordSeq u) := (range_map_wordSeq u).symm
  have hlen : ((List.range m).map (wordSeq u)).length = m := by simp
  apply List.ext_getElem
  · simp [hm]
  · intro i h1 h2
    simp only [List.getElem_append, hlen, List.getElem_map, List.getElem_range]
    split_ifs with hi
    · exact (wordSeq_of_lt h1).symm
    · have : i = m := by simp [hm] at h1; omega
      subst this
      have h3 := hz'
      rw [wordSeq_of_lt (by omega)] at h3
      simpa using h3

/-- Conversely a cone walk followed by an east step is an admissible past word (`r ≤ k`). -/
theorem pastWord_of_cone {k ℓ r n : ℕ} {w : List Step} (hw : IsConeWalk n ℓ r w) (hr : r ≤ k) :
    PastOKw k (w ++ [Step.east]) ∧ Lok (w ++ [Step.east]) ∧
      wordVec (w ++ [Step.east]) = ((ℓ : ℤ), -(r : ℤ)) := by
  have hcyl : ∀ i (h : i < (w ++ [Step.east]).length),
      wordSeq (w ++ [Step.east]) i = (w ++ [Step.east])[i] := by
    have := (mem_fixedCyl_iff _ _).1 (wordSeq_mem (w ++ [Step.east]))
    exact this
  have hA := quadA_of_cone_cyl hw hcyl
  obtain ⟨hn, hend, hcone⟩ := hw
  have hlen : (w ++ [Step.east]).length = n := by simp [← hn]
  have hvec : wordVec (w ++ [Step.east]) = ((ℓ : ℤ), -(r : ℤ)) := by
    rw [wordVec_eq_partSum, List.length_append, List.length_singleton, partSum_append_singleton, hend]
    exact Prod.ext (by simp [Step.vec]) (by simp [Step.vec]; omega)
  refine ⟨⟨Or.inr ⟨by omega, ?_⟩, ?_⟩, ?_, hvec⟩
  · rw [hlen]; simpa [hlen] using hA
  · have := ZwalkN_eq_wordVec_of_mem (wordSeq_mem (w ++ [Step.east]))
    rw [this, hvec]; simp; omega
  · intro j hj
    rcases Nat.lt_or_ge j (w.length + 1) with h | h
    · rw [partSum_append_le w _ (by omega)]
      by_cases hjw : j ≤ w.length
      · exact (hcone j hjw).1
      · omega
    · have : j = w.length + 1 := by simp at hj; omega
      subst this
      rw [partSum_append_singleton]
      have := (hcone w.length le_rfl).1
      simp [Step.vec]; omega

end BipolarBusemann.Internal.Quadrant

end
