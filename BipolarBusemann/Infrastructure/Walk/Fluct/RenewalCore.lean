/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Abstract renewal theory (analytic core of FL8)

Let `h : ℕ → ℝ` be a probability mass function on `{1, 2, …}` with finite mean `μ` and let `u` solve
the renewal recursion `u 0 = 1`, `u n = ∑_{a + b = n} h a · u b` (`n ≥ 1`), `u ≥ 0`
(`RenewalData`).  With `S x = ∑_{n ≤ x} u n` (`renewalPartial`) we prove, with finite sums and
power series only: `S 0 = 1`, `S` monotone, `S x ≤ x + 1`; the renewal equation
`S x = 1 + ∑_{j=1}^x h j S(x - j)`; subadditivity `S (x + y) ≤ S x + S y`; `(x + 1)/μ ≤ S x`;
and `S x / x → 1/μ` (elementary renewal theorem).  The key identity is
`∑_{n ≤ x} u n · c(x - n) = x + 1` with `c M = ∑_{m ≤ M} h̄ m`, `h̄ m = ∑_{j > m} h j`, which is
`(1 - H) U = 1` read off in the ring of power series.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace BipolarBusemann.Infrastructure.Walk.Fluct


/-- Hypotheses of the abstract renewal theory. -/
structure RenewalData (h u : ℕ → ℝ) : Prop where
  h_nonneg : ∀ j, 0 ≤ h j
  h_zero : h 0 = 0
  hasSum_h : HasSum h 1
  summable_mean : Summable fun j : ℕ => (j : ℝ) * h j
  u_nonneg : ∀ n, 0 ≤ u n
  u_zero : u 0 = 1
  u_succ : ∀ n, 1 ≤ n → u n = ∑ ij ∈ antidiagonal n, h ij.1 * u ij.2

/-- `S x = ∑_{n ≤ x} u n`. -/
def renewalPartial (u : ℕ → ℝ) (x : ℕ) : ℝ := ∑ n ∈ range (x + 1), u n

/-- `h̄ m = 1 - ∑_{j ≤ m} h j`. -/
def renewalTailFn (h : ℕ → ℝ) (m : ℕ) : ℝ := 1 - ∑ j ∈ range (m + 1), h j

/-- `c M = ∑_{m ≤ M} h̄ m`. -/
def renewalTailSum (h : ℕ → ℝ) (M : ℕ) : ℝ := ∑ m ∈ range (M + 1), renewalTailFn h m

variable {h u : ℕ → ℝ}

open PowerSeries

/-- The all-ones series. -/
def renewalOnes : PowerSeries ℝ := PowerSeries.mk fun _ => 1

theorem coeff_mul_renewalOnes (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (f * renewalOnes) = ∑ k ∈ range (n + 1), coeff k f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [renewalOnes]

theorem RenewalData.series_eq (R : RenewalData h u) :
    PowerSeries.mk u = 1 + PowerSeries.mk h * PowerSeries.mk u := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [R.u_zero, R.h_zero, coeff_mul]
  · rw [map_add, coeff_mul, coeff_mk, coeff_one, if_neg (by omega), zero_add]
    simp only [coeff_mk]
    exact R.u_succ n hn

theorem RenewalData.one_sub_mul (R : RenewalData h u) :
    (1 - PowerSeries.mk h) * PowerSeries.mk u = 1 := by
  have := R.series_eq
  linear_combination this

theorem RenewalData.coeff_mul_ones_eq (R : RenewalData h u) (n : ℕ) :
    coeff n (PowerSeries.mk u * renewalOnes) = renewalPartial u n := by
  rw [coeff_mul_renewalOnes]; simp [renewalPartial]


theorem RenewalData.partial_h_le (R : RenewalData h u) (m : ℕ) : ∑ j ∈ range (m + 1), h j ≤ 1 :=
  sum_le_hasSum _ (fun j _ => R.h_nonneg j) R.hasSum_h

theorem RenewalData.tailFn_nonneg (R : RenewalData h u) (m : ℕ) : 0 ≤ renewalTailFn h m := by
  unfold renewalTailFn; linarith [R.partial_h_le m]

theorem RenewalData.tailFn_le_one (R : RenewalData h u) (m : ℕ) : renewalTailFn h m ≤ 1 := by
  unfold renewalTailFn
  have : 0 ≤ ∑ j ∈ range (m + 1), h j := sum_nonneg fun j _ => R.h_nonneg j
  linarith

theorem RenewalData.tailFn_zero (R : RenewalData h u) : renewalTailFn h 0 = 1 := by
  simp [renewalTailFn, R.h_zero]

theorem RenewalData.tailSum_nonneg (R : RenewalData h u) (M : ℕ) : 0 ≤ renewalTailSum h M :=
  sum_nonneg fun m _ => R.tailFn_nonneg m

theorem RenewalData.tailSum_mono (R : RenewalData h u) : Monotone (renewalTailSum h) := by
  refine monotone_nat_of_le_succ fun M => ?_
  unfold renewalTailSum
  rw [sum_range_succ _ (M + 1)]
  linarith [R.tailFn_nonneg (M + 1)]

theorem RenewalData.one_le_tailSum (R : RenewalData h u) (M : ℕ) : 1 ≤ renewalTailSum h M := by
  have := R.tailSum_mono (Nat.zero_le M)
  have h0 : renewalTailSum h 0 = 1 := by simp [renewalTailSum, R.tailFn_zero]
  linarith

/-- The series `(1 - H) G`, with coefficients `h̄ m`. -/
def renewalHbar (h : ℕ → ℝ) : PowerSeries ℝ := (1 - PowerSeries.mk h) * renewalOnes

theorem coeff_renewalHbar (m : ℕ) : coeff m (renewalHbar h) = renewalTailFn h m := by
  unfold renewalHbar renewalTailFn
  rw [sub_mul, one_mul, map_sub, coeff_mul_renewalOnes]
  simp [renewalOnes]

theorem coeff_renewalHbar_mul_renewalOnes (M : ℕ) : coeff M (renewalHbar h * renewalOnes) = renewalTailSum h M := by
  rw [coeff_mul_renewalOnes]
  simp [renewalTailSum, coeff_renewalHbar]

theorem RenewalData.mul_hbar (R : RenewalData h u) :
    PowerSeries.mk u * renewalHbar h = renewalOnes := by
  unfold renewalHbar
  rw [← mul_assoc, mul_comm (PowerSeries.mk u), R.one_sub_mul, one_mul]

theorem coeff_renewalOnes_mul_renewalOnes (x : ℕ) : coeff x (renewalOnes * renewalOnes) = x + 1 := by
  rw [coeff_mul_renewalOnes]; simp [renewalOnes]

theorem coeff_mul_range (f g : PowerSeries ℝ) (x : ℕ) :
    coeff x (f * g) = ∑ n ∈ range (x + 1), coeff n f * coeff (x - n) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The identity `∑_{n ≤ x} u n · c(x - n) = x + 1`. -/
theorem RenewalData.sum_mul_tailSum (R : RenewalData h u) (x : ℕ) :
    ∑ n ∈ range (x + 1), u n * renewalTailSum h (x - n) = x + 1 := by
  have e : PowerSeries.mk u * (renewalHbar h * renewalOnes) = renewalOnes * renewalOnes := by
    rw [← mul_assoc, R.mul_hbar]
  have := congrArg (coeff x) e
  rw [coeff_renewalOnes_mul_renewalOnes, coeff_mul_range] at this
  simpa [coeff_renewalHbar_mul_renewalOnes] using this


theorem RenewalData.u_le_one (R : RenewalData h u) (n : ℕ) : u n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [R.u_zero]
    · rw [R.u_succ n hn]
      calc ∑ ij ∈ antidiagonal n, h ij.1 * u ij.2 ≤ ∑ ij ∈ antidiagonal n, h ij.1 := by
            refine sum_le_sum fun ij hij => ?_
            have hij := HasAntidiagonal.mem_antidiagonal.1 hij
            rcases Nat.lt_or_ge ij.2 n with hlt | hge
            · have := ih ij.2 hlt
              have := R.h_nonneg ij.1
              nlinarith
            · have : ij.1 = 0 := by omega
              rw [this, R.h_zero]; simp
        _ = ∑ i ∈ range (n + 1), h i :=
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => h i) n
        _ ≤ 1 := R.partial_h_le n

theorem RenewalData.partialSum_zero (R : RenewalData h u) : renewalPartial u 0 = 1 := by
  simp [renewalPartial, R.u_zero]

theorem RenewalData.partialSum_mono (R : RenewalData h u) : Monotone (renewalPartial u) := by
  refine monotone_nat_of_le_succ fun x => ?_
  unfold renewalPartial
  rw [sum_range_succ _ (x + 1)]
  linarith [R.u_nonneg (x + 1)]

theorem RenewalData.one_le_partialSum (R : RenewalData h u) (x : ℕ) : 1 ≤ renewalPartial u x := by
  have := R.partialSum_mono (Nat.zero_le x)
  rw [R.partialSum_zero] at this; exact this

theorem RenewalData.partialSum_le (R : RenewalData h u) (x : ℕ) : renewalPartial u x ≤ x + 1 := by
  unfold renewalPartial
  calc ∑ n ∈ range (x + 1), u n ≤ ∑ _n ∈ range (x + 1), (1 : ℝ) :=
        sum_le_sum fun n _ => R.u_le_one n
    _ = x + 1 := by simp

/-- The renewal equation `S x = 1 + ∑_{j=1}^x h j · S (x - j)`. -/
theorem RenewalData.partialSum_eq (R : RenewalData h u) (x : ℕ) :
    renewalPartial u x = 1 + ∑ j ∈ Finset.Icc 1 x, h j * renewalPartial u (x - j) := by
  set T := PowerSeries.mk u * renewalOnes with hTdef
  have hT : ∀ n, coeff n T = renewalPartial u n := fun n => R.coeff_mul_ones_eq n
  have e : T = renewalOnes + PowerSeries.mk h * T := by
    have := R.series_eq
    calc T = (1 + PowerSeries.mk h * PowerSeries.mk u) * renewalOnes := by rw [hTdef, ← this]
      _ = _ := by rw [hTdef]; ring
  have := congrArg (coeff x) e
  rw [map_add, coeff_mul_range (PowerSeries.mk h) T x, hT x] at this
  have h1 : coeff x (renewalOnes) = 1 := by simp [renewalOnes]
  rw [h1] at this
  simp only [coeff_mk, hT] at this
  rw [this]
  congr 1
  rw [sum_range_succ', R.h_zero]
  have : Finset.Icc 1 x = Finset.Ico 1 (x + 1) := by ext; simp
  rw [this, Finset.sum_Ico_eq_sum_range]
  simp only [zero_mul, add_zero, Nat.add_sub_cancel]
  refine sum_congr rfl fun k hk => ?_
  rw [add_comm 1 k]


theorem renewalTailSum_eq (h : ℕ → ℝ) (M : ℕ) :
    renewalTailSum h M = ∑ j ∈ range (M + 1), (j : ℝ) * h j + (M + 1) * (1 - ∑ j ∈ range (M + 1), h j) := by
  induction M with
  | zero => simp [renewalTailSum, renewalTailFn]
  | succ M ih =>
    have e1 : renewalTailSum h (M + 1) = renewalTailSum h M + renewalTailFn h (M + 1) := by
      unfold renewalTailSum; rw [sum_range_succ _ (M + 1)]
    rw [e1, ih]
    unfold renewalTailFn
    rw [sum_range_succ (fun j => (j : ℝ) * h j) (M + 1), sum_range_succ h (M + 1)]
    push_cast
    ring

theorem RenewalData.sum_le_tailSum (R : RenewalData h u) (M : ℕ) :
    ∑ j ∈ range (M + 1), (j : ℝ) * h j ≤ renewalTailSum h M := by
  rw [renewalTailSum_eq]
  have : 0 ≤ ((M : ℝ) + 1) * (1 - ∑ j ∈ range (M + 1), h j) :=
    mul_nonneg (by positivity) (by linarith [R.partial_h_le M])
  linarith

/-- The mean `μ = ∑ j h j`. -/
def renewalMean (h : ℕ → ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) * h j

theorem RenewalData.tailSum_le_mean (R : RenewalData h u) (M : ℕ) : renewalTailSum h M ≤ renewalMean h := by
  rw [renewalTailSum_eq]
  have hs1 := Summable.sum_add_tsum_nat_add (M + 1) R.summable_mean
  have hs2 := Summable.sum_add_tsum_nat_add (M + 1) R.hasSum_h.summable
  have hsh : Summable fun j : ℕ => h (j + (M + 1)) := (summable_nat_add_iff (M + 1)).2 R.hasSum_h.summable
  have hsm : Summable fun j : ℕ => ((j + (M + 1) : ℕ) : ℝ) * h (j + (M + 1)) :=
    (summable_nat_add_iff (M + 1)).2 R.summable_mean
  have key : ((M : ℝ) + 1) * (1 - ∑ j ∈ range (M + 1), h j) ≤
      ∑' j : ℕ, ((j + (M + 1) : ℕ) : ℝ) * h (j + (M + 1)) := by
    have : 1 - ∑ j ∈ range (M + 1), h j = ∑' j : ℕ, h (j + (M + 1)) := by
      rw [R.hasSum_h.tsum_eq] at hs2; linarith
    rw [this, ← tsum_mul_left]
    refine hsh.mul_left _ |>.tsum_le_tsum (fun j => ?_) hsm
    have := R.h_nonneg (j + (M + 1))
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  unfold renewalMean
  linarith

theorem RenewalData.tendsto_tailSum (R : RenewalData h u) :
    Filter.Tendsto (renewalTailSum h) Filter.atTop (nhds (renewalMean h)) := by
  have h1 : Filter.Tendsto (fun M : ℕ => ∑ j ∈ range (M + 1), (j : ℝ) * h j) Filter.atTop
      (nhds (renewalMean h)) :=
    (R.summable_mean.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun M => R.sum_le_tailSum M) (fun M => R.tailSum_le_mean M)

/-- (d): `(x + 1) ≤ μ S x`. -/
theorem RenewalData.add_one_le_mean_mul (R : RenewalData h u) (x : ℕ) :
    (x : ℝ) + 1 ≤ renewalMean h * renewalPartial u x := by
  rw [← R.sum_mul_tailSum x]
  unfold renewalPartial
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  exact (mul_le_mul_of_nonneg_left (R.tailSum_le_mean _) (R.u_nonneg n)).trans_eq (mul_comm _ _)


section Subadditive

variable (R : RenewalData h u) (x : ℕ)

/-- `u` restricted to indices `> x`. -/
def renewalUGt (u : ℕ → ℝ) (x : ℕ) : PowerSeries ℝ := PowerSeries.mk fun n => if x < n then u n else 0

/-- `u` restricted to indices `≤ x`. -/
def renewalULe (u : ℕ → ℝ) (x : ℕ) : PowerSeries ℝ := PowerSeries.mk fun n => if x < n then 0 else u n

/-- The first-passage kernel `W_x = (u|_{> x}) (1 - H)`. -/
def renewalFirstPassage (h u : ℕ → ℝ) (x : ℕ) : PowerSeries ℝ := renewalUGt u x * (1 - PowerSeries.mk h)

theorem renewalUGt_add_renewalULe : renewalUGt u x + renewalULe u x = PowerSeries.mk u := by
  ext n; simp only [renewalUGt, renewalULe, map_add, coeff_mk]; split_ifs <;> simp

theorem RenewalData.uGt_eq (R : RenewalData h u) :
    renewalUGt u x = renewalFirstPassage h u x * PowerSeries.mk u := by
  unfold renewalFirstPassage
  rw [mul_assoc, R.one_sub_mul, mul_one]

theorem RenewalData.firstPassage_eq (R : RenewalData h u) :
    renewalFirstPassage h u x = 1 - renewalULe u x + renewalULe u x * PowerSeries.mk h := by
  have := renewalUGt_add_renewalULe (u := u) x
  unfold renewalFirstPassage
  have e : renewalUGt u x = PowerSeries.mk u - renewalULe u x := by rw [← this]; ring
  rw [e]
  have := R.one_sub_mul
  linear_combination this

theorem RenewalData.coeff_firstPassage_le (R : RenewalData h u) {n : ℕ} (hn : n ≤ x) :
    coeff n (renewalFirstPassage h u x) = 0 := by
  unfold renewalFirstPassage
  rw [coeff_mul_range]
  refine sum_eq_zero fun k hk => ?_
  have : coeff k (renewalUGt u x) = 0 := by
    simp only [renewalUGt, coeff_mk]
    rw [if_neg]; have := Finset.mem_range.1 hk; omega
  rw [this, zero_mul]

theorem RenewalData.coeff_firstPassage_nonneg (R : RenewalData h u) (n : ℕ) :
    0 ≤ coeff n (renewalFirstPassage h u x) := by
  by_cases hn : n ≤ x
  · rw [R.coeff_firstPassage_le x hn]
  · push_neg at hn
    rw [R.firstPassage_eq x, map_add, map_sub, coeff_mul_range]
    have h1 : coeff n (1 : PowerSeries ℝ) = 0 := by rw [coeff_one, if_neg (by omega)]
    have h2 : coeff n (renewalULe u x) = 0 := by simp only [renewalULe, coeff_mk]; rw [if_pos hn]
    rw [h1, h2]
    simp only [zero_sub, neg_zero, zero_add]
    refine sum_nonneg fun k _ => mul_nonneg ?_ ?_
    · simp only [renewalULe, coeff_mk]; split_ifs
      · exact le_rfl
      · exact R.u_nonneg k
    · simp only [coeff_mk]; exact R.h_nonneg _

theorem RenewalData.sum_firstPassage_le (R : RenewalData h u) (N : ℕ) :
    ∑ n ∈ range (N + 1), coeff n (renewalFirstPassage h u x) ≤ 1 := by
  have e1 : renewalFirstPassage h u x * renewalOnes = renewalUGt u x * renewalHbar h := by
    unfold renewalFirstPassage renewalHbar; ring
  have h1 : ∑ n ∈ range (N + 1), coeff n (renewalFirstPassage h u x) =
      coeff N (renewalUGt u x * renewalHbar h) := by
    rw [← e1, coeff_mul_renewalOnes]
  rw [h1, coeff_mul_range]
  have h2 : (1 : ℝ) = ∑ n ∈ range (N + 1), u n * renewalTailFn h (N - n) := by
    have := congrArg (coeff N) R.mul_hbar
    rw [coeff_mul_range] at this
    simp only [coeff_mk, coeff_renewalHbar] at this
    rw [this]; simp [renewalOnes]
  rw [h2]
  refine sum_le_sum fun k _ => ?_
  rw [coeff_renewalHbar]
  refine mul_le_mul_of_nonneg_right ?_ (R.tailFn_nonneg _)
  simp only [renewalUGt, coeff_mk]; split_ifs
  · exact le_rfl
  · exact R.u_nonneg k

theorem RenewalData.partialSum_sub (R : RenewalData h u) {N : ℕ} (hN : x ≤ N) :
    renewalPartial u N - renewalPartial u x = coeff N (renewalUGt u x * renewalOnes) := by
  rw [coeff_mul_renewalOnes]
  unfold renewalPartial
  have : ∑ k ∈ range (N + 1), coeff k (renewalUGt u x) = ∑ k ∈ range (N + 1), (if x < k then u k else 0) := by
    simp [renewalUGt]
  rw [this]
  rw [← Finset.sum_range_add_sum_Ico (fun k => if x < k then u k else 0)
    (show x + 1 ≤ N + 1 by omega)]
  have h1 : ∑ k ∈ range (x + 1), (if x < k then u k else 0) = 0 :=
    sum_eq_zero fun k hk => by rw [if_neg]; have := Finset.mem_range.1 hk; omega
  have h2 : ∑ k ∈ Ico (x + 1) (N + 1), (if x < k then u k else 0) =
      ∑ k ∈ Ico (x + 1) (N + 1), u k :=
    sum_congr rfl fun k hk => by rw [if_pos]; have := Finset.mem_Ico.1 hk; omega
  rw [h1, h2, zero_add]
  have hsplit := Finset.sum_range_add_sum_Ico u (show x + 1 ≤ N + 1 by omega)
  linarith

/-- (c): subadditivity `S (x + y) ≤ S x + S y`. -/
theorem RenewalData.partialSum_add_le (R : RenewalData h u) (x y : ℕ) :
    renewalPartial u (x + y) ≤ renewalPartial u x + renewalPartial u y := by
  have h1 := R.partialSum_sub x (N := x + y) (by omega)
  have e : renewalUGt u x * renewalOnes = renewalFirstPassage h u x * (PowerSeries.mk u * renewalOnes) := by
    rw [R.uGt_eq x]; ring
  rw [e, coeff_mul_range] at h1
  have h2 : renewalPartial u (x + y) - renewalPartial u x ≤ renewalPartial u y := by
    rw [h1]
    calc ∑ n ∈ range (x + y + 1), coeff n (renewalFirstPassage h u x) *
          coeff (x + y - n) (PowerSeries.mk u * renewalOnes)
        ≤ ∑ n ∈ range (x + y + 1), coeff n (renewalFirstPassage h u x) * renewalPartial u y := by
          refine sum_le_sum fun n hn' => ?_
          have hn := Finset.mem_range.1 hn'
          rw [R.coeff_mul_ones_eq]
          by_cases hnx : n ≤ x
          · rw [R.coeff_firstPassage_le x hnx]; simp
          · exact mul_le_mul_of_nonneg_left (R.partialSum_mono (by omega))
              (R.coeff_firstPassage_nonneg x n)
      _ = (∑ n ∈ range (x + y + 1), coeff n (renewalFirstPassage h u x)) * renewalPartial u y := by
          rw [Finset.sum_mul]
      _ ≤ 1 * renewalPartial u y :=
          mul_le_mul_of_nonneg_right (R.sum_firstPassage_le x _) (by linarith [R.one_le_partialSum y])
      _ = _ := one_mul _
  linarith

end Subadditive


section Limit

theorem RenewalData.partialSum_sub_le (R : RenewalData h u) {x y : ℕ} (hxy : y ≤ x) :
    0 ≤ renewalPartial u x - renewalPartial u y ∧ renewalPartial u x - renewalPartial u y ≤ renewalPartial u (x - y) := by
  refine ⟨by linarith [R.partialSum_mono hxy], ?_⟩
  have := R.partialSum_add_le y (x - y)
  rw [show y + (x - y) = x by omega] at this
  linarith

theorem RenewalData.abs_partialSum_sub_le (R : RenewalData h u) (x : ℕ) (a : ℤ) (h : 0 ≤ (x : ℤ) + a) :
    |renewalPartial u (x + a).toNat - renewalPartial u x| ≤ renewalPartial u a.natAbs := by
  rcases le_or_gt 0 a with ha | ha
  · have h1 : (x + a).toNat = x + a.natAbs := by omega
    rw [h1]
    have := R.partialSum_sub_le (x := x + a.natAbs) (y := x) (by omega)
    rw [show x + a.natAbs - x = a.natAbs by omega] at this
    rw [abs_of_nonneg this.1]; exact this.2
  · have h1 : (x : ℤ) = ((x + a).toNat : ℤ) + a.natAbs := by omega
    have h2 : x = (x + a).toNat + a.natAbs := by omega
    have := R.partialSum_sub_le (x := x) (y := (x + a).toNat) (by omega)
    rw [show x - (x + a).toNat = a.natAbs by omega] at this
    rw [abs_of_nonpos (by linarith [this.1])]
    linarith [this.2]

theorem RenewalData.one_le_mean (R : RenewalData h u) : 1 ≤ renewalMean h :=
  (R.one_le_tailSum 0).trans (R.tailSum_le_mean 0)

theorem RenewalData.tailSum_mul_partialSum_le (R : RenewalData h u) {K x : ℕ} (hK : K ≤ x) :
    renewalTailSum h K * renewalPartial u (x - K) ≤ x + 1 := by
  rw [← R.sum_mul_tailSum x]
  unfold renewalPartial
  rw [Finset.mul_sum]
  calc ∑ n ∈ range (x - K + 1), renewalTailSum h K * u n
      ≤ ∑ n ∈ range (x - K + 1), u n * renewalTailSum h (x - n) := by
        refine sum_le_sum fun n hn => ?_
        have := Finset.mem_range.1 hn
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (R.tailSum_mono (by omega)) (R.u_nonneg n)
    _ ≤ ∑ n ∈ range (x + 1), u n * renewalTailSum h (x - n) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun n _ _ => mul_nonneg (R.u_nonneg n) (R.tailSum_nonneg _))

/-- (e): the elementary renewal theorem `S x / x → 1 / μ`. -/
theorem RenewalData.tendsto_partialSum_div (R : RenewalData h u) :
    Filter.Tendsto (fun x : ℕ => renewalPartial u x / x) Filter.atTop (nhds (1 / renewalMean h)) := by
  have hμ : 0 < renewalMean h := lt_of_lt_of_le one_pos R.one_le_mean
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have h1 := R.add_one_le_mean_mul x
    have : 1 / renewalMean h ≤ renewalPartial u x / x := by
      rw [div_le_div_iff₀ hμ hx']
      nlinarith
    linarith
  · intro a ha
    have hinv : Filter.Tendsto (fun K => (renewalTailSum h K)⁻¹) Filter.atTop (nhds (renewalMean h)⁻¹) :=
      R.tendsto_tailSum.inv₀ hμ.ne'
    obtain ⟨K, hK⟩ := (Filter.Tendsto.eventually_lt_const (by simpa using ha) hinv).exists
    have hc : 0 < renewalTailSum h K := lt_of_lt_of_le one_pos (R.one_le_tailSum K)
    have hlim : Filter.Tendsto (fun x : ℕ => (1 + 1 / (x : ℝ)) / renewalTailSum h K +
        renewalPartial u K * (1 / (x : ℝ))) Filter.atTop
        (nhds ((1 + 0) / renewalTailSum h K + renewalPartial u K * 0)) :=
      (((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).div_const _).add
        (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat))
    have hlt : (1 + 0) / renewalTailSum h K + renewalPartial u K * 0 < a := by
      simpa using hK
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), Filter.eventually_ge_atTop (K + 1)] with x hx hxK
    have hx' : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have h1 := R.tailSum_mul_partialSum_le (K := K) (x := x) (by omega)
    have h2 := R.partialSum_add_le (x - K) K
    rw [show x - K + K = x by omega] at h2
    have h3 : renewalPartial u (x - K) ≤ (x + 1) / renewalTailSum h K := by
      rw [le_div_iff₀ hc]; linarith
    have h4 : renewalPartial u x ≤ (x + 1) / renewalTailSum h K + renewalPartial u K := by linarith
    calc renewalPartial u x / x ≤ ((x + 1) / renewalTailSum h K + renewalPartial u K) / x :=
          div_le_div_of_nonneg_right h4 hx'.le
      _ = (1 + 1 / (x : ℝ)) / renewalTailSum h K + renewalPartial u K * (1 / (x : ℝ)) := by
          field_simp
      _ < a := hx

end Limit


end BipolarBusemann.Infrastructure.Walk.Fluct
