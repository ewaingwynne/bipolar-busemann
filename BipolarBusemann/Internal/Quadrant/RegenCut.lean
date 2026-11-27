/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Regen
public import Mathlib.Data.Nat.Nth

/-!
# Cut times `T_m` of a walk (G2, S37.1 and the combinatorial half of S37.2)

For a sequence `ω : ℕ → α` with step functions `lstep`, `rstep`, the cut times are the `n ≥ 1` with
`ω ∈ A_n ∩ B_n` (`Gs lstep rstep n`).  `cutTime ω m` is the `m`-th of them, `cutTime ω 0 = 0`.

* `cutTime_succ_eq_iff`: for `n ≥ 1`, `T_{m+1} = n` iff `n` is a cut time with exactly `m` cut times
  below it.
* `cutTime_succ_eq_Etr_inter`: the characterisation `{T_{m+1} = n} = E_{m,n} ∩ B_n` with
  `E_{m,n}` an event of the first `n` coordinates (`depsBelow_Etr`).
* `cutTime_strictMono`, `le_cutTime`: when there are infinitely many cut times, the `T_m` are
  strictly increasing.
* `cutTime_succ_add`: `T_{m+1}(ω) = T_1(ω) + T_m(θ_{T_1} ω)`.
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

/-- The `m`-th cut time `T_m` (`T_0 = 0`; junk value `0` if there are fewer than `m` cut times). -/
def cutTime (lstep rstep : α → ℤ) (ω : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.nth (fun n => ω ∈ Gs lstep rstep n) m

theorem cutTime_zero (ω : ℕ → α) : cutTime lstep rstep ω 0 = 0 := rfl

theorem cutTime_succ (ω : ℕ → α) (m : ℕ) :
    cutTime lstep rstep ω (m + 1) = Nat.nth (fun n => ω ∈ Gs lstep rstep n) m := rfl

theorem not_mem_Gs_zero (ω : ℕ → α) : ω ∉ Gs lstep rstep 0 := fun h => by simp [Gs] at h

theorem cutTime_succ_eq_iff (ω : ℕ → α) {m n : ℕ} (hn : 1 ≤ n) :
    cutTime lstep rstep ω (m + 1) = n ↔
      ω ∈ Gs lstep rstep n ∧ Nat.count (fun j => ω ∈ Gs lstep rstep j) n = m := by
  rw [cutTime_succ]
  constructor
  · intro h
    have hne : Nat.nth (fun j => ω ∈ Gs lstep rstep j) m ≠ 0 := by omega
    have hp := Nat.nth_mem_of_ne_zero hne
    rw [h] at hp
    refine ⟨hp, ?_⟩
    have hlt : ∀ hf : (Set.ofPred fun j => ω ∈ Gs lstep rstep j).Finite, m < #hf.toFinset :=
      fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hne hf
    have := Nat.count_nth hlt
    rwa [h] at this
  · rintro ⟨hp, hc⟩
    have := Nat.nth_count (p := fun j => ω ∈ Gs lstep rstep j) hp
    rwa [hc] at this

/-- The truncated cut-time count: `E_{m,n}` is the event that `A_n` holds and exactly `m` indices
`j ∈ [1, n)` satisfy the truncated cut condition `A_j ∩ {L_i ≥ L_j, j ≤ i ≤ n}`. -/
def Etr (lstep rstep : α → ℤ) (m n : ℕ) : Set (ℕ → α) :=
  {ω | ω ∈ Aset rstep n ∧ #{j ∈ range n | 1 ≤ j ∧ ω ∈ Aset rstep j ∧
    ∀ i, j ≤ i → i ≤ n → Lsum lstep j ω ≤ Lsum lstep i ω} = m}

theorem depsBelow_Etr (m n : ℕ) : DepsBelow n (Etr lstep rstep m n) := by
  intro ω ω' h
  have hL : ∀ j ≤ n, Lsum lstep j ω = Lsum lstep j ω' := fun j hj => Lsum_congr hj h
  have hA : ∀ j ≤ n, (ω ∈ Aset rstep j ↔ ω' ∈ Aset rstep j) := fun j hj =>
    depsBelow_Aset rstep j ω ω' (fun i hi => h i (by omega))
  have hfil : {j ∈ range n | 1 ≤ j ∧ ω ∈ Aset rstep j ∧
      ∀ i, j ≤ i → i ≤ n → Lsum lstep j ω ≤ Lsum lstep i ω} =
      {j ∈ range n | 1 ≤ j ∧ ω' ∈ Aset rstep j ∧
      ∀ i, j ≤ i → i ≤ n → Lsum lstep j ω' ≤ Lsum lstep i ω'} := by
    refine Finset.filter_congr fun j hj => ?_
    have hjn : j < n := Finset.mem_range.1 hj
    rw [hA j hjn.le]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hin => ?_
    rw [hL j hjn.le, hL i hin]
  simp only [Etr, Set.mem_ofPred_eq]
  rw [hfil, hA n le_rfl]

theorem measurableSet_Etr (m n : ℕ) [Nonempty α] : MeasurableSet (Etr lstep rstep m n) :=
  (depsBelow_Etr m n).measurableSet

/-- **Characterisation of `{T_{m+1} = n}` (S37.2 `#char`).** For `n ≥ 1`,
`{T_{m+1} = n} = E_{m,n} ∩ B_n`, with `E_{m,n}` an event of the first `n` coordinates. -/
theorem cutTime_succ_eq_Etr_inter (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {ω | cutTime lstep rstep ω (m + 1) = n} = Etr lstep rstep m n ∩ Bset lstep n := by
  ext ω
  rw [Set.mem_ofPred_eq, cutTime_succ_eq_iff ω hn, Nat.count_eq_card_filter_range]
  have key : ω ∈ Bset lstep n → {j ∈ range n | ω ∈ Gs lstep rstep j} =
      {j ∈ range n | 1 ≤ j ∧ ω ∈ Aset rstep j ∧
        ∀ i, j ≤ i → i ≤ n → Lsum lstep j ω ≤ Lsum lstep i ω} := fun hB => by
    refine Finset.filter_congr fun j hj => ?_
    have hjn : j < n := Finset.mem_range.1 hj
    simp only [Gs, Set.mem_ofPred_eq]
    rw [← mem_Bset_iff_trunc hB hjn.le]
  have hG : ω ∈ Gs lstep rstep n ↔ ω ∈ Aset rstep n ∧ ω ∈ Bset lstep n := by simp [Gs, hn]
  rw [hG]
  simp only [Etr, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hA, hB⟩, hc⟩
    refine ⟨⟨hA, ?_⟩, hB⟩
    rw [← key hB]; exact hc
  · rintro ⟨⟨hA, hc⟩, hB⟩
    refine ⟨⟨hA, hB⟩, ?_⟩
    rw [key hB]; exact hc

section Infinite

variable {ω : ℕ → α}

theorem cutTime_mem (hinf : {n | ω ∈ Gs lstep rstep n}.Infinite) (m : ℕ) :
    ω ∈ Gs lstep rstep (cutTime lstep rstep ω (m + 1)) :=
  Nat.nth_mem_of_infinite (p := fun n => ω ∈ Gs lstep rstep n) hinf m

theorem one_le_cutTime_succ (hinf : {n | ω ∈ Gs lstep rstep n}.Infinite) (m : ℕ) :
    1 ≤ cutTime lstep rstep ω (m + 1) := (cutTime_mem hinf m).1

/-- The cut times are strictly increasing when there are infinitely many. -/
theorem cutTime_strictMono (hinf : {n | ω ∈ Gs lstep rstep n}.Infinite) :
    StrictMono (cutTime lstep rstep ω) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  cases m with
  | zero => exact one_le_cutTime_succ hinf 0
  | succ m =>
    exact Nat.nth_strictMono (p := fun n => ω ∈ Gs lstep rstep n) hinf (Nat.lt_succ_self m)

theorem le_cutTime (hinf : {n | ω ∈ Gs lstep rstep n}.Infinite) (m : ℕ) :
    m ≤ cutTime lstep rstep ω m := (cutTime_strictMono hinf).id_le m

theorem cutTime_one_mem_Tfirst (hinf : {n | ω ∈ Gs lstep rstep n}.Infinite) :
    ω ∈ Tfirst lstep rstep (cutTime lstep rstep ω 1) := by
  refine ⟨cutTime_mem hinf 0, fun j hj1 hjn hjG => ?_⟩
  have h0 : cutTime lstep rstep ω 1 =
      sInf {n | ω ∈ Gs lstep rstep n} := by
    rw [cutTime_succ, Nat.nth_zero]
  have : cutTime lstep rstep ω 1 ≤ j := by rw [h0]; exact Nat.sInf_le hjG
  omega

theorem infinite_shift_of_Tfirst {a : ℕ} (hinf : {n | ω ∈ Gs lstep rstep n}.Infinite)
    (h : ω ∈ Tfirst lstep rstep a) : {i | shiftN a ω ∈ Gs lstep rstep i}.Infinite := by
  intro hfin
  apply hinf
  rw [setOf_Gs_of_mem_Tfirst h]
  exact (hfin.image _).insert _

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] in
theorem count_shift_aux (p p' : ℕ → Prop) {a : ℕ} (h0 : ∀ j < a, ¬ p j) (ha : p a)
    (h' : ∀ i, 1 ≤ i → (p (a + i) ↔ p' i)) (h0' : ¬ p' 0) (i : ℕ) :
    Nat.count p (a + (i + 1)) = Nat.count p' (i + 1) + 1 := by
  rw [Nat.count_add]
  have e0 : Nat.count p a = 0 := by
    rw [Nat.count_eq_card_filter_range]
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]
    exact fun x hx => h0 x hx
  rw [e0, zero_add, Nat.count_succ', Nat.count_succ', if_pos (by simpa using ha), if_neg h0']
  have : (fun k => p (a + (k + 1))) = (fun k => p' (k + 1)) :=
    funext fun k => propext (by rw [← add_assoc]; exact h' (k + 1) (by omega))
  simp only [add_zero]
  rw [show Nat.count (fun k => p (a + (k + 1))) i = Nat.count (fun k => p' (k + 1)) i from by
    congr 1]

/-- **Iteration of the first cut time**: `T_{m+1}(ω) = T_1(ω) + T_m(θ_{T_1} ω)`. -/
theorem cutTime_succ_add (hinf : {n | ω ∈ Gs lstep rstep n}.Infinite) (m : ℕ) :
    cutTime lstep rstep ω (m + 1) =
      cutTime lstep rstep ω 1 + cutTime lstep rstep (shiftN (cutTime lstep rstep ω 1) ω) m := by
  set a := cutTime lstep rstep ω 1 with ha
  have hT := cutTime_one_mem_Tfirst hinf
  rw [← ha] at hT
  have hinf' := infinite_shift_of_Tfirst hinf hT
  cases m with
  | zero => simp [cutTime_zero, ha]
  | succ m =>
    have hmem : ∀ i, 1 ≤ i → (ω ∈ Gs lstep rstep (a + i) ↔ shiftN a ω ∈ Gs lstep rstep i) :=
      fun i hi => mem_Gs_add_iff hi hT.1.2.1
    set n' := cutTime lstep rstep (shiftN a ω) (m + 1) with hn'
    have hn'1 : 1 ≤ n' := one_le_cutTime_succ hinf' m
    have hp : ω ∈ Gs lstep rstep (a + n') := (hmem n' hn'1).2 (cutTime_mem hinf' m)
    have hc : Nat.count (fun j => ω ∈ Gs lstep rstep j) (a + n') = m + 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn'1
      rw [hk, count_shift_aux (fun j => ω ∈ Gs lstep rstep j)
        (fun j => shiftN a ω ∈ Gs lstep rstep j) (a := a)
        (fun j hj hG => hT.2 j hG.1 hj hG) hT.1 hmem (not_mem_Gs_zero _) k, ← hk]
      have := Nat.count_nth_of_infinite (p := fun j => shiftN a ω ∈ Gs lstep rstep j) hinf' m
      rw [hn']; exact congrArg (· + 1) this
    have := Nat.nth_count (p := fun j => ω ∈ Gs lstep rstep j) hp
    rw [hc] at this
    rw [cutTime_succ, this]

end Infinite

end BipolarBusemann.Internal.Quadrant.Regen
