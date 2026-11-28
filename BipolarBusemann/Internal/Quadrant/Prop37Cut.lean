/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.RegenAdd
public import BipolarBusemann.Internal.Quadrant.BeadLaw

/-!
# Prop 3.7, step 1: the last cut time `T_{m_k}` as a past/future decomposition (packet G5; S37.1, S37.3)

`qT ζ k = T_{m_k}`, the last cut time `T_m` with `T_m ≤ τ_k^R`.  Almost surely
(`ae_qT_eq_iff`), for every `n`,
`T_{m_k} = n ⟺ PastOK k n ζ ∧ θ_n ζ ∈ FutSet (-k - R̂(n))`:

* `PastOK k n ζ`: `n = 0` or `A_n`, and `R̂(n) ≥ -k` (an event of the first `n` coordinates);
* `FutSet c`: `L̂' ≥ 0` forever (this is `B_n` for the unshifted walk) and every cut time `i` of the
  shifted walk has `R̂'(i) < c`.

This is the walk-level content of [BG25, Lemma 4.13] (the `E_{l,r}(k)` of its proof): the past is
a first-passage word, the future condition only involves the shifted walk.  `measurable_qT` shows
that `qT` is a measurable `ℕ`-valued function.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

/-- `n` is a cut time of the quadrant walk: `n ≥ 1`, `A_n`, `B_n`. -/
def qCut (ζ : ℕ → Step) (n : ℕ) : Prop := 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n

/-- `T_{m_k}`: the last cut time `T_m ≤ τ_k^R` (`bg25:eq4.8`). -/
def qT (ζ : ℕ → Step) (k : ℕ) : ℕ := qCutTime ζ (qMk ζ k)

/-- The past condition (an event of the first `n` coordinates): `n = 0` or `A_n`, and `R̂(n) ≥ -k`. -/
def PastOK (k n : ℕ) (ζ : ℕ → Step) : Prop :=
  (n = 0 ∨ (1 ≤ n ∧ ζ ∈ quadA n)) ∧ -(k : ℤ) ≤ (ZwalkN ζ n).2

/-- The future condition at threshold `c`: `L̂ ≥ 0` forever and every cut time `i` has `R̂(i) < c`. -/
def FutSet (c : ℤ) : Set (ℕ → Step) :=
  {ζ | (∀ i, 0 ≤ (ZwalkN ζ i).1) ∧ ∀ i, qCut ζ i → (ZwalkN ζ i).2 < c}

theorem ZwalkN_add_shiftN (ζ : ℕ → Step) (s j : ℕ) :
    ZwalkN ζ (s + j) = ZwalkN ζ s + ZwalkN (shiftN s ζ) j := by
  simp [ZwalkN, Finset.sum_range_add, shiftN]

theorem quadB_iff_shift (ζ : ℕ → Step) (n : ℕ) :
    ζ ∈ quadB n ↔ ∀ i, 0 ≤ (ZwalkN (shiftN n ζ) i).1 := by
  simp only [quadB, Set.mem_ofPred_eq]
  constructor
  · intro h i
    have := h (n + i) (by omega)
    rw [ZwalkN_add_shiftN] at this
    simp only [Prod.fst_add] at this
    omega
  · intro h j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have := h i
    rw [ZwalkN_add_shiftN]
    simp only [Prod.fst_add]
    omega

theorem quadA_zero (ζ : ℕ → Step) : ζ ∈ quadA 0 := by
  simp [quadA]

theorem qCut_add_iff {ζ : ℕ → Step} {n i : ℕ} (hi : 1 ≤ i) (hA : ζ ∈ quadA n) :
    qCut ζ (n + i) ↔ qCut (shiftN n ζ) i := by
  have h := mem_Gs_add_iff (lstep := Walk.Lstep) (rstep := Walk.Rstep) (ω := ζ) hi
    (by rwa [Walk.Aset_Rstep_eq])
  have e1 := mem_Gs_iff ζ (n + i)
  have e2 := mem_Gs_iff (shiftN n ζ) i
  simp only [qCut]
  rw [← e1, ← e2]
  exact h

theorem qCut_iff_mem_Gs (ζ : ℕ → Step) (n : ℕ) :
    qCut ζ n ↔ ζ ∈ Gs Walk.Lstep Walk.Rstep n := (mem_Gs_iff ζ n).symm

/-! ### Skip-free walk facts -/

/-- A level reached at or below `-k` is hit exactly (downward skip-free), at a time `≥ 1`. -/
theorem exists_hit_of_le {ζ : ℕ → Step} {k : ℕ} (hk : 1 ≤ k) {j : ℕ}
    (h : (ZwalkN ζ j).2 ≤ -(k : ℤ)) : ∃ j', j' ≤ j ∧ 1 ≤ j' ∧ (ZwalkN ζ j').2 = -(k : ℤ) := by
  induction j with
  | zero =>
    have : (ZwalkN ζ 0).2 = 0 := by rw [ZwalkN_zero']
    omega
  | succ j ih =>
    by_cases hj : (ZwalkN ζ j).2 ≤ -(k : ℤ)
    · obtain ⟨j', h1, h2, h3⟩ := ih hj
      exact ⟨j', by omega, h2, h3⟩
    · have := R_succ_ge ζ j
      exact ⟨j + 1, le_rfl, by omega, by omega⟩

/-- Before (and at) the hitting time `τ_k^R`, `R̂ ≥ -k`. -/
theorem R_ge_of_le_tauR {ζ : ℕ → Step} {k : ℕ} (hk : 1 ≤ k)
    (hτ : ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ)) {j : ℕ} (hj : j ≤ qTauR ζ k) :
    -(k : ℤ) ≤ (ZwalkN ζ j).2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j', hj', h1, h2⟩ := exists_hit_of_le hk (le_of_lt hlt)
  have hmin : qTauR ζ k ≤ j' := Nat.sInf_le ⟨h1, h2⟩
  have hspec := Nat.sInf_mem (s := {n | 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ)}) hτ
  have hR : (ZwalkN ζ (qTauR ζ k)).2 = -(k : ℤ) := hspec.2
  have : j = qTauR ζ k := by omega
  rw [this, hR] at hlt
  omega

/-- A time `c` with `A_c` and `R̂(c) ≥ -k` is at most `τ_k^R`. -/
theorem le_tauR_of_quadA {ζ : ℕ → Step} {k : ℕ} (hτ : ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ))
    {c : ℕ} (hc : ζ ∈ quadA c) (hR : -(k : ℤ) ≤ (ZwalkN ζ c).2) : c ≤ qTauR ζ k := by
  by_contra hlt
  push Not at hlt
  have hspec := Nat.sInf_mem (s := {n | 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ)}) hτ
  have h1 : (ZwalkN ζ (qTauR ζ k)).2 = -(k : ℤ) := hspec.2
  have := hc (qTauR ζ k) hlt
  omega

/-! ### Characterisation of `T_{m_k}` -/

/-- Deterministic characterisation of `T_{m_k}`: the largest `n ∈ {0} ∪ {cut times}` with `R̂(n) ≥ -k`. -/
theorem qT_eq_iff_max {ζ : ℕ → Step} {k : ℕ} (hk : 1 ≤ k)
    (hmono : StrictMono (qCutTime ζ))
    (hmem : ∀ m, qCut ζ (qCutTime ζ (m + 1)))
    (hrange : ∀ n, qCut ζ n → ∃ m, qCutTime ζ (m + 1) = n)
    (hτ : ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ))
    (hm : BddAbove {m | qCutTime ζ m ≤ qTauR ζ k}
      ∧ qCutTime ζ (qMk ζ k) ≤ qTauR ζ k) {n : ℕ} :
    qT ζ k = n ↔ (n = 0 ∨ qCut ζ n) ∧ -(k : ℤ) ≤ (ZwalkN ζ n).2 ∧
      ∀ c, qCut ζ c → -(k : ℤ) ≤ (ZwalkN ζ c).2 → c ≤ n := by
  obtain ⟨hbdd, hle⟩ := hm
  have hT0 : qCutTime ζ 0 = 0 := qCutTime_zero ζ
  -- properties of `qT`
  have hcut : qT ζ k = 0 ∨ qCut ζ (qT ζ k) := by
    unfold qT
    cases h : qMk ζ k with
    | zero => left; rw [hT0]
    | succ m => right; exact hmem m
  have hR : -(k : ℤ) ≤ (ZwalkN ζ (qT ζ k)).2 := R_ge_of_le_tauR hk hτ hle
  have hmax : ∀ c, qCut ζ c → -(k : ℤ) ≤ (ZwalkN ζ c).2 → c ≤ qT ζ k := by
    intro c hc hRc
    obtain ⟨m, rfl⟩ := hrange c hc
    have hcτ : qCutTime ζ (m + 1) ≤ qTauR ζ k := le_tauR_of_quadA hτ hc.2.1 hRc
    have : m + 1 ≤ qMk ζ k := le_csSup hbdd hcτ
    exact hmono.monotone this
  constructor
  · intro h
    rw [← h]
    exact ⟨hcut, hR, hmax⟩
  · rintro ⟨hn, hRn, hmaxn⟩
    apply le_antisymm
    · rcases hcut with h0 | hc
      · omega
      · exact hmaxn _ hc hR
    · rcases hn with rfl | hc
      · exact Nat.zero_le _
      · exact hmax n hc hRn

/-- Past/future decomposition of `{T_{m_k} = n}` (`bg25:lem4.13`, proof). -/
theorem qT_eq_iff_of_good {ζ : ℕ → Step} {k : ℕ} (hk : 1 ≤ k)
    (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hmono : StrictMono (qCutTime ζ))
    (hmem : ∀ m, qCut ζ (qCutTime ζ (m + 1)))
    (hrange : ∀ n, qCut ζ n → ∃ m, qCutTime ζ (m + 1) = n)
    (hτ : ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ))
    (hm : BddAbove {m | qCutTime ζ m ≤ qTauR ζ k}
      ∧ qCutTime ζ (qMk ζ k) ≤ qTauR ζ k) (n : ℕ) :
    qT ζ k = n ↔ PastOK k n ζ ∧ shiftN n ζ ∈ FutSet (-(k : ℤ) - (ZwalkN ζ n).2) := by
  rw [qT_eq_iff_max hk hmono hmem hrange hτ hm]
  have hshift : ∀ i, ZwalkN ζ (n + i) = ZwalkN ζ n + ZwalkN (shiftN n ζ) i :=
    fun i => ZwalkN_add_shiftN ζ n i
  constructor
  · rintro ⟨hn, hRn, hmax⟩
    have hA : ζ ∈ quadA n := by
      rcases hn with rfl | hc
      · exact quadA_zero ζ
      · exact hc.2.1
    refine ⟨⟨?_, hRn⟩, ?_, ?_⟩
    · rcases hn with h0 | hc
      · exact Or.inl h0
      · exact Or.inr ⟨hc.1, hc.2.1⟩
    · rcases hn with rfl | hc
      · have e : shiftN 0 ζ = ζ := by funext i; simp [shiftN]
        rw [e]; exact hL
      · exact (quadB_iff_shift ζ n).1 hc.2.2
    · intro i hi
      have hi1 : 1 ≤ i := hi.1
      by_contra hge
      push Not at hge
      have hc : qCut ζ (n + i) := (qCut_add_iff hi1 hA).2 hi
      have hR : -(k : ℤ) ≤ (ZwalkN ζ (n + i)).2 := by
        rw [hshift]; simp only [Prod.snd_add]; omega
      have := hmax _ hc hR
      omega
  · rintro ⟨⟨hn, hRn⟩, hL', hfut⟩
    have hA : ζ ∈ quadA n := by
      rcases hn with rfl | hc
      · exact quadA_zero ζ
      · exact hc.2
    refine ⟨?_, hRn, ?_⟩
    · rcases hn with h0 | hc
      · exact Or.inl h0
      · exact Or.inr ⟨hc.1, hc.2, (quadB_iff_shift ζ n).2 hL'⟩
    · intro c hc hRc
      by_contra hlt
      push Not at hlt
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      have hi1 : 1 ≤ i := by omega
      have h1 := (qCut_add_iff hi1 hA).1 hc
      have h2 := hfut i h1
      rw [hshift] at hRc
      simp only [Prod.snd_add] at hRc
      omega

/-- Almost surely, for all `k ≥ 1` and `n`: `T_{m_k} = n` iff the past condition holds and the future
lies in `FutSet`. -/
theorem ae_qT_eq_iff (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      (qT ζ k = n ↔ PastOK k n ζ ∧ shiftN n ζ ∈ FutSet (-(k : ℤ) - (ZwalkN ζ n).2)) := by
  filter_upwards [ae_L_nonneg W hμ, ae_qCutTime_strictMono W hμ, ae_qCutTime_mem W hμ,
    ae_qCutTime_range W hμ, ae_tauR_finite W hμ, ae_qMk W hμ] with ζ hL hmono hmem hrange hτ hMk k hk n
  refine qT_eq_iff_of_good hk hL hmono (fun m => hmem m) (fun n hn => ?_) (hτ k hk)
    ⟨(hMk.1 k hk).1, (hMk.1 k hk).2.1⟩ n
  exact (hrange n).1 hn

end BipolarBusemann.Internal.Quadrant

end
