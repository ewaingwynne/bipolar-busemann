module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ZhatLawStop

/-!
# The law of `Ẑ` (packet B4): the event decomposition of the cylinders of `Ẑ`

For a word `w` of length `n`, `ZlZEv w` is the event that `Ẑ ζ` starts with `w` (on good `ζ`).  By the recursion
`zl_zhat_lt`, `zl_zhat_eq`, `zl_zhat_add` it is the union of

* `ZlD0 w`: `ζ` starts with `w` and `L ≥ 0` up to time `n` (the first piece has not ended), and
* `ZlDev w a`, `a < n`: `ζ` starts with `w|[0,a)`, jumps below `0` at step `a` (the replaced jump), `w a = east`,
  and the sequence shifted by the stopping time `N^R_1` lies in `ZlZEv (w.drop (a+1))`

(`zl_zev_iff`).  These events are pairwise disjoint (`disjoint_*`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant MeasureTheory

/-- The cylinder of the word `w`. -/
def zl_cylL (w : List Step) : Set (ℕ → Step) := {ζ | ∀ i (h : i < w.length), ζ i = w[i]}

/-- All partial sums of the first coordinate of `w` are nonnegative. -/
def ZlNN (w : List Step) : Prop := ∀ j ≤ w.length, 0 ≤ (partSum w j).1

/-- `Ẑ ζ` starts with the word `w`. -/
def ZlZEv (w : List Step) : Set (ℕ → Step) := {ζ | ZlGoodSeq ζ ∧ ∀ i (h : i < w.length), Zhat ζ i = w[i]}

/-- The first piece of `Ẑ` has not ended by time `n`. -/
def ZlD0 (w : List Step) : Set (ℕ → Step) := {ζ | ζ ∈ zl_cylL w ∧ ∀ j ≤ w.length, 0 ≤ Lw1 ζ j}

/-- The first piece ends with the (replaced) jump at step `a`. -/
def ZlAev (w : List Step) (a : ℕ) : Set (ℕ → Step) :=
  {ζ | ζ ∈ zl_cylL (w.take a) ∧ descTime ζ 0 = some (a + 1) ∧ w[a]? = some Step.east}

/-- The first piece ends at step `a`, and the rest of `Ẑ` produces `w.drop (a+1)`. -/
def ZlDev (w : List Step) (a : ℕ) : Set (ℕ → Step) :=
  ZlAev w a ∩ {ζ | zl_tauR1 ζ ≠ ⊤} ∩ {ζ | shiftN (zl_tauR1 ζ).toNat ζ ∈ ZlZEv (w.drop (a + 1))}

theorem zl_partSum_zero' (w : List Step) : partSum w 0 = 0 := by simp [partSum]

theorem zl_partSum_add' (w : List Step) (a j : ℕ) :
    partSum w (a + j) = partSum w a + partSum (w.drop a) j := by
  unfold partSum
  rw [List.take_add, List.map_append, List.sum_append]

theorem zl_drop_eq_cons {w : List Step} {a : ℕ} {s : Step} (h : w[a]? = some s) :
    w.drop a = s :: w.drop (a + 1) := by
  obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons ha

theorem zl_partSum_succ' {w : List Step} {a : ℕ} {s : Step} (h : w[a]? = some s) :
    partSum w (a + 1) = partSum w a + s.vec := by
  rw [zl_partSum_add']
  congr 1
  unfold partSum
  rw [zl_drop_eq_cons h]
  simp

theorem ZlZwalkN_zero' (ζ : ℕ → Step) : ZwalkN ζ 0 = 0 := by simp [ZwalkN]

theorem ZlZwalkN_cylL {w : List Step} {ζ : ℕ → Step} (h : ζ ∈ zl_cylL w) :
    ∀ j, j ≤ w.length → ZwalkN ζ j = partSum w j := by
  intro j
  induction j with
  | zero => intro _; rw [ZlZwalkN_zero', zl_partSum_zero']
  | succ j ih =>
    intro hj
    have hj' : j < w.length := hj
    rw [ZwalkN_succ, ih hj'.le, zl_partSum_succ' (List.getElem?_eq_getElem hj'), h j hj']

theorem ZlLw1_cylL {w : List Step} {ζ : ℕ → Step} (h : ζ ∈ zl_cylL w) {j : ℕ} (hj : j ≤ w.length) :
    Lw1 ζ j = (partSum w j).1 := by
  simp [Lw1, ZlZwalkN_cylL h j hj]

theorem ZlLw1_zero (ζ : ℕ → Step) : Lw1 ζ 0 = 0 := by simp [Lw1, ZlZwalkN_zero']

theorem ZlNLk_zero_eq {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {a : ℕ}
    (h : descTime ζ 0 = some (a + 1)) : NLk ζ 0 = a + 1 := by
  have := zl_descTime_nlOf hL 0
  rw [h] at this
  exact (Option.some.inj this).symm

theorem zl_zev_iff (w : List Step) {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) :
    ζ ∈ ZlZEv w ↔ ζ ∈ ZlD0 w ∨ ∃ a ∈ Finset.range w.length, ζ ∈ ZlDev w a := by
  have hNL0 : 0 < NLk ζ 0 := NRk_lt_NLk hG.1 0
  have hNLs := NLk_spec hG.1 0
  constructor
  · rintro ⟨-, hz⟩
    by_cases hn : w.length ≤ NLk ζ 0 - 1
    · left
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · rw [← hz i hi, zl_zhat_lt hG (by omega)]
      · rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0; rw [ZlLw1_zero]
        · have := hNLs.2.2 j (by rw [NRk_zero]; exact hpos) (by omega)
          rw [NRk_zero, ZlLw1_zero] at this
          exact this
    · right
      push Not at hn
      refine ⟨NLk ζ 0 - 1, Finset.mem_range.2 hn, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro i hi
        have hi' : i < NLk ζ 0 - 1 := by simp at hi; exact hi.1
        rw [List.getElem_take, ← hz i (by omega), zl_zhat_lt hG hi']
      · rw [show NLk ζ 0 - 1 + 1 = NLk ζ 0 by omega]
        have := zl_descTime_nlOf hG.1 0
        exact this
      · rw [List.getElem?_eq_getElem hn, ← hz _ hn, zl_zhat_eq hG]
      · simp only [Set.mem_ofPred_eq, zl_tauR1_of_good hG]
        exact ENat.natCast_ne_top _
      · simp only [Set.mem_ofPred_eq, zl_tauR1_of_good hG, ENat.toNat_natCast]
        refine ⟨hG.shift _, fun i hi => ?_⟩
        rw [← zl_zhat_add hG i, List.getElem_drop]
        exact hz _ (by simp at hi; omega)
  · rintro (⟨hc, hn⟩ | ⟨a, ha, ⟨⟨hA1, hA2, hA3⟩, hA4⟩, hA5⟩)
    · refine ⟨hG, fun i hi => ?_⟩
      have hle : w.length ≤ NLk ζ 0 - 1 := by
        by_contra hlt
        push Not at hlt
        have := hn (NLk ζ 0) (by omega)
        have := hNLs.2.1
        simp only [NRk_zero] at this
        rw [ZlLw1_zero] at this
        omega
      rw [zl_zhat_lt hG (by omega), hc i hi]
    · have ha' := Finset.mem_range.1 ha
      have hNL := ZlNLk_zero_eq hG.1 hA2
      have hz' : NLk ζ 0 - 1 = a := by omega
      simp only [Set.mem_ofPred_eq, zl_tauR1_of_good hG, ENat.toNat_natCast] at hA4 hA5
      refine ⟨hG, fun i hi => ?_⟩
      rcases lt_trichotomy i a with h | h | h
      · rw [zl_zhat_lt hG (by omega), hA1 i (by simpa using ⟨h, hi⟩), List.getElem_take]
      · subst h
        have e : Zhat ζ i = Step.east := by have := zl_zhat_eq hG; rwa [hz'] at this
        rw [List.getElem?_eq_getElem hi] at hA3
        rw [e]
        exact (Option.some.inj hA3).symm
      · obtain ⟨m, rfl⟩ : ∃ m, i = a + 1 + m := ⟨i - (a + 1), by omega⟩
        have := hA5.2 m (by simp; omega)
        rw [List.getElem_drop] at this
        have e : Zhat ζ (a + 1 + m) = Zhat (shiftN (NRk ζ 1) ζ) m := by
          have := zl_zhat_add hG m; rwa [hz'] at this
        rw [e]
        exact this

end BipolarBusemann.Internal.Section4

end
