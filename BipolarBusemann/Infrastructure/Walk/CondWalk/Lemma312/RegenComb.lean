/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Reduction

/-!
# Regeneration combinatorics (TB6, part 1; BG25 Lemma 4.9, deterministic content)

`Gs n = {1 ≤ n} ∩ A_n ∩ B_n` is the event that `n ≥ 1` is a "cut time".  We prove the three
deterministic facts behind the regeneration argument:
* shifting at a cut time: for `ω ∈ A_n` and `i ≥ 1`, `ω ∈ Gs (n + i) ↔ θₙ ω ∈ Gs i`
  (`mem_Gs_add_iff`);
* the first cut time `n` is `(C_n ∩ B_n)` with `C_n` an event of the first `n` coordinates
  (`Tfirst_eq`, `depsBelow_Ctrunc`);
* the cut times of `ω` after the first one `n` are the shifted cut times of `θₙ ω`, so the count is
  `1 +` the shifted count (`encard_Gs_of_mem_Tfirst`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {lstep rstep : α → ℤ}

theorem shiftN_shiftN (n i : ℕ) (ω : ℕ → α) : shiftN i (shiftN n ω) = shiftN (n + i) ω := by
  funext k; simp only [shiftN]; congr 1; omega

theorem Lsum_zero' (lstep : α → ℤ) (ω : ℕ → α) : Lsum lstep 0 ω = 0 := by simp [Lsum]

/-- Cut times: `n ≥ 1`, `A_n` and `B_n`. -/
def Gs (lstep rstep : α → ℤ) (n : ℕ) : Set (ℕ → α) :=
  {ω | 1 ≤ n ∧ ω ∈ Aset rstep n ∧ ω ∈ Bset lstep n}

theorem mem_Aset_add_iff {ω : ℕ → α} {n i : ℕ} (hi : 1 ≤ i) (hA : ω ∈ Aset rstep n) :
    ω ∈ Aset rstep (n + i) ↔ shiftN n ω ∈ Aset rstep i := by
  simp only [Aset, Set.mem_ofPred_eq] at *
  have e : ∀ j, Lsum rstep (n + j) ω = Lsum rstep n ω + Lsum rstep j (shiftN n ω) :=
    fun j => Lsum_add_shift n j ω
  constructor
  · intro h j' hj'
    have := h (n + j') (by omega)
    rw [e, e] at this; linarith
  · intro h j hj
    by_cases hjn : n ≤ j
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hjn
      have := h j' (by omega)
      rw [e, e]; linarith
    · have h0 := h 0 (by omega)
      have hn := hA j (by omega)
      rw [Lsum_zero'] at h0
      rw [e]; linarith

theorem mem_Bset_add_iff {ω : ℕ → α} {n i : ℕ} :
    ω ∈ Bset lstep (n + i) ↔ shiftN n ω ∈ Bset lstep i := by
  simp only [Bset, Set.mem_ofPred_eq]
  have e : ∀ j, Lsum lstep (n + j) ω = Lsum lstep n ω + Lsum lstep j (shiftN n ω) :=
    fun j => Lsum_add_shift n j ω
  constructor
  · intro h j hj
    have := h (n + j) (by omega)
    rw [e, e] at this; linarith
  · intro h j hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
    have := h j' (by omega)
    rw [e, e]; linarith

theorem mem_Gs_add_iff {ω : ℕ → α} {n i : ℕ} (hi : 1 ≤ i) (hA : ω ∈ Aset rstep n) :
    ω ∈ Gs lstep rstep (n + i) ↔ shiftN n ω ∈ Gs lstep rstep i := by
  simp only [Gs, Set.mem_ofPred_eq]
  rw [mem_Aset_add_iff hi hA, mem_Bset_add_iff]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨hi, h1, h2⟩
  · rintro ⟨_, h1, h2⟩; exact ⟨by omega, h1, h2⟩

theorem mem_Bset_iff_trunc {ω : ℕ → α} {n j : ℕ} (hB : ω ∈ Bset lstep n) (hj : j ≤ n) :
    ω ∈ Bset lstep j ↔ ∀ i, j ≤ i → i ≤ n → Lsum lstep j ω ≤ Lsum lstep i ω := by
  simp only [Bset, Set.mem_ofPred_eq] at *
  constructor
  · intro h i hi _; exact h i hi
  · intro h i hi
    by_cases hin : i ≤ n
    · exact h i hi hin
    · exact (h n hj le_rfl).trans (hB i (by omega))

/-- The first cut time is `n`. -/
def Tfirst (lstep rstep : α → ℤ) (n : ℕ) : Set (ℕ → α) :=
  {ω | ω ∈ Gs lstep rstep n ∧ ∀ j, 1 ≤ j → j < n → ω ∉ Gs lstep rstep j}

/-- `C_n`: `A_n` and no truncated cut time in `[1, n)`; an event of the first `n` coordinates. -/
def Ctrunc (lstep rstep : α → ℤ) (n : ℕ) : Set (ℕ → α) :=
  {ω | ω ∈ Aset rstep n ∧ ∀ j, 1 ≤ j → j < n → ¬ (ω ∈ Aset rstep j ∧
    ∀ i, j ≤ i → i ≤ n → Lsum lstep j ω ≤ Lsum lstep i ω)}

theorem Tfirst_eq {n : ℕ} (hn : 1 ≤ n) :
    Tfirst lstep rstep n = Ctrunc lstep rstep n ∩ Bset lstep n := by
  ext ω
  simp only [Tfirst, Ctrunc, Gs, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨_, hA, hB⟩, h⟩
    refine ⟨⟨hA, fun j hj1 hjn ⟨hAj, htr⟩ => ?_⟩, hB⟩
    exact h j hj1 hjn ⟨hj1, hAj, (mem_Bset_iff_trunc hB hjn.le).2 htr⟩
  · rintro ⟨⟨hA, h⟩, hB⟩
    refine ⟨⟨hn, hA, hB⟩, fun j hj1 hjn ⟨_, hAj, hBj⟩ => ?_⟩
    exact h j hj1 hjn ⟨hAj, (mem_Bset_iff_trunc hB hjn.le).1 hBj⟩

theorem Tfirst_zero : Tfirst lstep rstep 0 = ∅ := by
  ext ω; simp [Tfirst, Gs]

theorem depsBelow_Ctrunc (n : ℕ) : DepsBelow n (Ctrunc lstep rstep n) := by
  intro ω ω' h
  have hL : ∀ j ≤ n, Lsum lstep j ω = Lsum lstep j ω' := fun j hj => Lsum_congr hj h
  have hA : ∀ j ≤ n, (ω ∈ Aset rstep j ↔ ω' ∈ Aset rstep j) := fun j hj =>
    depsBelow_Aset rstep j ω ω' (fun i hi => h i (by omega))
  simp only [Ctrunc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hA n le_rfl).1 h1, fun j hj1 hjn ⟨h3, h4⟩ => h2 j hj1 hjn ⟨(hA j hjn.le).2 h3, ?_⟩⟩
    intro i hi hin
    rw [hL j hjn.le, hL i hin]; exact h4 i hi hin
  · rintro ⟨h1, h2⟩
    refine ⟨(hA n le_rfl).2 h1, fun j hj1 hjn ⟨h3, h4⟩ => h2 j hj1 hjn ⟨(hA j hjn.le).1 h3, ?_⟩⟩
    intro i hi hin
    rw [← hL j hjn.le, ← hL i hin]; exact h4 i hi hin

theorem Tfirst_disjoint {n n' : ℕ} (h : n ≠ n') :
    Disjoint (Tfirst lstep rstep n) (Tfirst lstep rstep n') := by
  rw [Set.disjoint_left]
  rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact h4 n h1.1 hlt h1
  · exact h2 n' h3.1 hlt h3

theorem exists_Tfirst {ω : ℕ → α} (h : ∃ n, ω ∈ Gs lstep rstep n) : ∃ n, ω ∈ Tfirst lstep rstep n := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun j _ hj hmem => ?_⟩
  exact Nat.find_min h hj hmem

/-- After the first cut time `n`, the cut times are `n` and the shifted cut times of `θₙ ω`. -/
theorem setOf_Gs_of_mem_Tfirst {ω : ℕ → α} {n : ℕ} (h : ω ∈ Tfirst lstep rstep n) :
    {n' | ω ∈ Gs lstep rstep n'} =
      insert n ((fun i => n + i) '' {i | shiftN n ω ∈ Gs lstep rstep i}) := by
  obtain ⟨hn, hmin⟩ := h
  ext n'
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
  constructor
  · intro hn'
    rcases lt_trichotomy n' n with hlt | heq | hgt
    · exact absurd hn' (hmin n' hn'.1 hlt)
    · exact Or.inl heq
    · right
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have hi : 1 ≤ n + i + 1 - n := by omega
      refine ⟨i + 1, ?_, by omega⟩
      have := (mem_Gs_add_iff (lstep := lstep) (ω := ω) (n := n) (i := i + 1) (by omega) hn.2.1).1
        (by simpa [add_assoc] using hn')
      exact this
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact hn
    · have hi1 : 1 ≤ i := hi.1
      exact (mem_Gs_add_iff hi1 hn.2.1).2 hi

theorem encard_Gs_of_mem_Tfirst {ω : ℕ → α} {n : ℕ} (h : ω ∈ Tfirst lstep rstep n) :
    {n' | ω ∈ Gs lstep rstep n'}.encard = {i | shiftN n ω ∈ Gs lstep rstep i}.encard + 1 := by
  rw [setOf_Gs_of_mem_Tfirst h, Set.encard_insert_of_notMem]
  · congr 1
    exact (add_right_injective n).encard_image _
  · rintro ⟨i, hi, hin⟩
    have : 1 ≤ i := hi.1
    simp only at hin
    omega

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
