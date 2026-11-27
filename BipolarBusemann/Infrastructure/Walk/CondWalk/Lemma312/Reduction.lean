/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Markov

/-!
# TB1: the reduction of `∑ₙ P̂₀(Aₙ ∩ Bₙ)`

With `A_n = {R_n ≤ R_j - 1, j < n}` and `B_n = {L_j ≥ L_n, j ≥ n}` (paper (3.5)),
* `Phat_inter_shift_of_depsBelow`: the Markov property at `n` for events of the first `n`
  coordinates: `P̂ₓ(A ∩ θₙ⁻¹ B) = ∫_A P̂_{x + L_n}(B) dP̂ₓ`;
* `Phat_zero_A_inter_B`: `P̂₀(A_n ∩ B_n) = ∫_{A_n} 1/U(L̂_n) dP̂₀` (Lemma 3.10 with `s = 0`);
* `exists_first_hit`: the deterministic first-hitting step for a downward skip-free path.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- `A_n = {R_n ≤ R_j - 1 for all j < n}` (a strict new minimum of `R`). -/
def Aset (rstep : α → ℤ) (n : ℕ) : Set (ℕ → α) :=
  {ω | ∀ j < n, Lsum rstep n ω ≤ Lsum rstep j ω - 1}

/-- `B_n = {L_j ≥ L_n for all j ≥ n}`. -/
def Bset (lstep : α → ℤ) (n : ℕ) : Set (ℕ → α) :=
  {ω | ∀ j, n ≤ j → Lsum lstep n ω ≤ Lsum lstep j ω}

theorem Bset_eq (lstep : α → ℤ) (n : ℕ) : Bset lstep n = shiftN n ⁻¹' Fnn lstep := by
  ext ω
  simp only [Bset, Fnn, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro h j
    have := h (n + j) (by omega)
    rw [Lsum_add_shift] at this
    linarith
  · intro h j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have := h k
    rw [Lsum_add_shift]
    linarith

theorem measurableSet_Bset (lstep : α → ℤ) (n : ℕ) : MeasurableSet (Bset lstep n) := by
  rw [Bset_eq]; exact measurable_shiftN n (measurableSet_Fnn lstep)

theorem depsBelow_Aset (rstep : α → ℤ) (n : ℕ) : DepsBelow n (Aset rstep n) := by
  intro ω ω' h
  simp only [Aset, Set.mem_ofPred_eq]
  have h1 : ∀ j ≤ n, Lsum rstep j ω = Lsum rstep j ω' := fun j hj => Lsum_congr hj h
  constructor
  · intro hω j hj
    rw [← h1 n le_rfl, ← h1 j hj.le]; exact hω j hj
  · intro hω j hj
    rw [h1 n le_rfl, h1 j hj.le]; exact hω j hj

theorem measurableSet_Aset (rstep : α → ℤ) (n : ℕ) : MeasurableSet (Aset rstep n) := by
  have : Aset rstep n = ⋂ j ∈ Finset.range n, {ω | Lsum rstep n ω ≤ Lsum rstep j ω - 1} := by
    ext ω; simp [Aset]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ =>
    measurableSet_le (measurable_Lsum rstep n) ((measurable_Lsum rstep j).sub_const 1)

section
variable {q : Measure α} {lstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- **Markov property at a deterministic time for events of the past.** -/
theorem Phat_inter_shift_of_depsBelow (x n : ℕ) {A : Set (ℕ → α)} (hA : MeasurableSet A)
    (hdep : DepsBelow n A) {B : Set (ℕ → α)} (hB : MeasurableSet B) :
    Phat q lstep x (A ∩ shiftN n ⁻¹' B) =
      ∫⁻ ω in A, Phat q lstep (level lstep x n ω) B ∂(Phat q lstep x) := by
  haveI : Nonempty α := nonempty_of_isProbabilityMeasure q
  rw [← lintegral_indicator hA]
  have hH : DepFun n (A.indicator fun ω => Phat q lstep (level lstep x n ω) B) := by
    intro ω ω' h
    by_cases h1 : ω ∈ A
    · have h2 : ω' ∈ A := (hdep ω ω' h).1 h1
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, level_congr x n h]
    · have h2 : ω' ∉ A := fun h2 => h1 ((hdep ω ω' h).2 h2)
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [lintegral_eq_tsum_cylW _ hH,
    measure_eq_tsum_cylW _ n (hA.inter (measurable_shiftN n hB))]
  refine tsum_congr fun w => ?_
  set u := extWord w
  have e : cylW w = cyl n u := by
    rw [← cylW_eq_cyl (n := n)]; congr 1; funext i; exact (extWord_apply w i).symm
  by_cases hu : u ∈ A
  · have hsub : cylW w ⊆ A := fun ω hω => (hdep u ω (fun i hi => by
      have := hω ⟨i, hi⟩; simp only [u, extWord, dif_pos hi]; exact this.symm)).1 hu
    have : cylW w ∩ (A ∩ shiftN n ⁻¹' B) = cyl n u ∩ shiftN n ⁻¹' B := by
      rw [e] at hsub ⊢
      ext ω; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, hsub h1, h3⟩
    rw [this, Phat_cyl_inter_shift x n u hB, Set.indicator_of_mem hu, e, mul_comm]
    rfl
  · have : cylW w ∩ (A ∩ shiftN n ⁻¹' B) = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hω hωA _
      exact hu ((hdep u ω (fun i hi => by
        have := hω ⟨i, hi⟩; simp only [u, extWord, dif_pos hi]; exact this.symm)).2 hωA)
    rw [this, measure_empty, Set.indicator_of_notMem hu, zero_mul]

/-- **TB1 (exact identity).** `P̂₀(A_n ∩ B_n) = ∫_{A_n} 1/U(L̂_n) dP̂₀`. -/
theorem Phat_zero_A_inter_B (rstep : α → ℤ) (n : ℕ) :
    Phat q lstep 0 (Aset rstep n ∩ Bset lstep n) =
      ∫⁻ ω in Aset rstep n,
        ENNReal.ofReal (1 / renewalU (q.map lstep) (level lstep 0 n ω)) ∂(Phat q lstep 0) := by
  rw [Bset_eq, Phat_inter_shift_of_depsBelow 0 n (measurableSet_Aset rstep n)
    (depsBelow_Aset rstep n) (measurableSet_Fnn lstep)]
  refine lintegral_congr fun ω => ?_
  rw [Phat_Fnn]

end

/-- Deterministic first hitting of `-k` by a downward skip-free integer path: if `r 0 = 0`,
`r (j+1) ≥ r j - 1` and `r n ≤ -k`, there is `m ≤ n` with `r m = -k` and `r j > -k` for `j < m`. -/
theorem exists_first_hit (r : ℕ → ℤ) (h0 : r 0 = 0) (hstep : ∀ j, r j - 1 ≤ r (j + 1)) (k n : ℕ)
    (h : r n ≤ -(k : ℤ)) : ∃ m ≤ n, r m = -(k : ℤ) ∧ ∀ j < m, -(k : ℤ) < r j := by
  classical
  have hex : ∃ m, r m ≤ -(k : ℤ) := ⟨n, h⟩
  set m := Nat.find hex with hm
  have hmle : m ≤ n := Nat.find_min' hex h
  have hrm : r m ≤ -(k : ℤ) := Nat.find_spec hex
  have hlt : ∀ j < m, -(k : ℤ) < r j := fun j hj => by
    have := Nat.find_min hex hj
    omega
  refine ⟨m, hmle, ?_, hlt⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · rw [hm0, h0] at hrm ⊢; omega
  · have h1 := hlt (m - 1) (by omega)
    have h2 := hstep (m - 1)
    rw [Nat.sub_add_cancel hm0] at h2
    omega

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
