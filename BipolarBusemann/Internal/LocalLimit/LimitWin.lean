/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.LimitCond
public import BipolarBusemann.Internal.LocalLimit.LimitTV
public import BipolarBusemann.Internal.LocalLimit.BallPlane

/-!
# From balls of the finite map to window patterns (packet LL-B5, deliverable 3, part 2)

* `evB r' c0 m j`: the event that the radius-`r'` ball of the finite cone map `stage ζ 0 m` around
  `λ_j` is `c0`; it is `evT` of the cylinder `{x | x.ball r' = c0}`;
* `PG K r'`, `PGc K r' c0`: the patterns on which `G_{K,r'}` holds, resp. holds with window ball
  `c0`;
* `evB_sub_window`, `window_sub_evB`: by Lemma DC (iii), at an inner position the events `evB` and
  `window ∈ PGc` differ only inside `window ∉ PG`;
* `abs_avg_sub_pSet_le`: averaged over `j < n`, the ball probability is within `2K/n +
  pSet ρ n (2K) (PG)ᶜ` of `pSet ρ n (2K) PGc`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Finset
open BipolarBusemann.Infrastructure.BlockHoeffding (window)

namespace BipolarBusemann

namespace Internal.LocalLimit.Limit

open Ball KState

/-- The event that the radius-`r'` ball of `stage ζ 0 m` rooted at `λ_j` is `c0`. -/
def evB (r' : ℕ) (c0 : BallClass) (m j : ℕ) : Set (ℤ → Step) :=
  {ξ | IsBallAtSub r' (stage ξ 0 m) Set.univ ∅ (2 * lamId (shiftSeq ξ 0) j) c0}

theorem evT_cyl_eq (r' : ℕ) (c0 : BallClass) (m j : ℕ) (hj : j ≤ m) :
    evT {x : LocalMap | x.ball r' = c0} m j hj = evB r' c0 m j := by
  ext ξ
  show (locOf (shiftSeq ξ 0) m j hj).ball r' = c0 ↔
    IsBallAtSub r' (stageN (shiftSeq ξ 0) m) Set.univ ∅ (2 * lamId (shiftSeq ξ 0) j) c0
  rw [isBallAtSub_univ_iff (good_stageN _ _)]
  constructor
  · intro h
    exact ⟨by have := lamId_lt_ext (shiftSeq ξ 0) hj; omega, h⟩
  · rintro ⟨hr, h⟩
    exact h

/-- Patterns on which `G_{K,r'}` holds. -/
def PG (K r' : ℕ) : Set (Fin (2 * K) → Step) := {p | GPat K r' p}

/-- Patterns on which `G_{K,r'}` holds and the window ball is `c0`. -/
def PGc (K r' : ℕ) (c0 : BallClass) : Set (Fin (2 * K) → Step) :=
  {p | GPat K r' p ∧ BPat K r' p = c0}

theorem evB_sub_window (r' : ℕ) (c0 : BallClass) {m K u : ℕ} (hu : u + 2 * K < m + 1) :
    evB r' c0 m (u + K) ⊆
      {ξ | window (2 * K) u ξ ∈ PGc K r' c0} ∪ {ξ | window (2 * K) u ξ ∈ (PG K r')ᶜ} := by
  intro ξ hξ
  by_cases hG : GPat K r' (window (2 * K) u ξ)
  · left
    have h := dc_finite ξ (n := m + 1) (j := u + K) (K := K) (r := r') (by omega) (by omega)
      (by simpa using hG) c0
    simp only [Nat.add_sub_cancel] at h
    have e : ((u + K : ℕ) : ℤ) - (K : ℤ) = (u : ℤ) := by omega
    rw [e] at h
    exact ⟨hG, (h.1 hξ).symm⟩
  · right; exact hG

theorem window_sub_evB (r' : ℕ) (c0 : BallClass) {m K u : ℕ} (hu : u + 2 * K < m + 1) :
    {ξ | window (2 * K) u ξ ∈ PGc K r' c0} ⊆
      evB r' c0 m (u + K) ∪ {ξ | window (2 * K) u ξ ∈ (PG K r')ᶜ} := by
  intro ξ hξ
  left
  obtain ⟨hG, hB⟩ := hξ
  have h := dc_finite ξ (n := m + 1) (j := u + K) (K := K) (r := r') (by omega) (by omega)
    (by simpa using hG) c0
  simp only [Nat.add_sub_cancel] at h
  have e : ((u + K : ℕ) : ℤ) - (K : ℤ) = (u : ℤ) := by omega
  rw [e] at h
  exact h.2 hB.symm

theorem abs_real_evB_sub_le (ρ : Measure (ℤ → Step)) [IsFiniteMeasure ρ] (r' : ℕ) (c0 : BallClass)
    {m K u : ℕ} (hu : u + 2 * K < m + 1) :
    |ρ.real (evB r' c0 m (u + K)) - ρ.real {ξ | window (2 * K) u ξ ∈ PGc K r' c0}| ≤
      ρ.real {ξ | window (2 * K) u ξ ∈ (PG K r')ᶜ} := by
  have h1 := (measureReal_mono (μ := ρ) (evB_sub_window r' c0 hu)).trans
    (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := ρ) (window_sub_evB r' c0 hu)).trans
    (measureReal_union_le _ _)
  rw [abs_le]
  constructor <;> linarith

/-- Averaging: for `n = m + 1 ≥ 2K` the average of the ball probabilities over the `n` positions is
within `2K/n + pSet ρ n (2K) (PG)ᶜ` of `pSet ρ n (2K) PGc`. -/
theorem abs_avg_sub_pSet_le (ρ : Measure (ℤ → Step)) [IsProbabilityMeasure ρ] (r' : ℕ)
    (c0 : BallClass) {m K : ℕ} (hn : 2 * K ≤ m + 1) :
    |((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (m + 1), ρ.real (evB r' c0 m j) -
        pSet ρ (m + 1) (2 * K) (PGc K r' c0)| ≤
      2 * K / ((m + 1 : ℕ) : ℝ) + pSet ρ (m + 1) (2 * K) (PG K r')ᶜ := by
  set n := m + 1 with hnn
  have hn0 : (0 : ℝ) < n := by positivity
  set a : ℕ → ℝ := fun j => ρ.real (evB r' c0 m j) with ha
  have ha01 : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := fun j => ⟨measureReal_nonneg, measureReal_le_one⟩
  -- split the sum over `range n`
  have hsplit : ∑ j ∈ range n, a j =
      ∑ j ∈ range K, a j + ∑ u ∈ range (n - 2 * K), a (u + K) +
        ∑ j ∈ Ico (n - K) n, a j := by
    have e1 : ∑ j ∈ range n, a j = ∑ j ∈ range (n - K), a j + ∑ j ∈ Ico (n - K) n, a j := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : n - K ≤ n)]
    have e2 : ∑ j ∈ range (n - K), a j = ∑ j ∈ range K, a j + ∑ j ∈ Ico K (n - K), a j := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : K ≤ n - K)]
    have e3 : ∑ j ∈ Ico K (n - K), a j = ∑ u ∈ range (n - 2 * K), a (u + K) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by congr 1; omega) fun u _ => ?_
      rw [add_comm]
    rw [e1, e2, e3]
  have hb1 : ∑ j ∈ range K, a j ≤ K := by
    calc ∑ j ∈ range K, a j ≤ ∑ j ∈ range K, (1 : ℝ) := Finset.sum_le_sum fun j _ => (ha01 j).2
      _ = K := by simp
  have hb2 : ∑ j ∈ Ico (n - K) n, a j ≤ K := by
    calc ∑ j ∈ Ico (n - K) n, a j ≤ ∑ j ∈ Ico (n - K) n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (ha01 j).2
      _ = K := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          have : n - (n - K) = K := by omega
          rw [this]
  have hb1' : 0 ≤ ∑ j ∈ range K, a j := Finset.sum_nonneg fun j _ => (ha01 j).1
  have hb2' : 0 ≤ ∑ j ∈ Ico (n - K) n, a j := Finset.sum_nonneg fun j _ => (ha01 j).1
  -- the `pSet` sums over `range (n - 2K)`
  have hpS : ∀ A : Set (Fin (2 * K) → Step), pSet ρ n (2 * K) A =
      (n : ℝ)⁻¹ * ∑ u ∈ range (n - 2 * K), ρ.real {ξ | window (2 * K) u ξ ∈ A} := by
    intro A
    unfold pSet
    congr 1
    rw [← Finset.sum_filter]
    have : (range n).filter (fun j => j + 2 * K < n) = range (n - 2 * K) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this]
  rw [hpS, hpS, hsplit]
  have hmid : |∑ u ∈ range (n - 2 * K), (a (u + K) -
      ρ.real {ξ | window (2 * K) u ξ ∈ PGc K r' c0})| ≤
      ∑ u ∈ range (n - 2 * K), ρ.real {ξ | window (2 * K) u ξ ∈ (PG K r')ᶜ} := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    have hu' : u + 2 * K < m + 1 := by simp only [Finset.mem_range] at hu; omega
    exact abs_real_evB_sub_le ρ r' c0 hu'
  rw [Finset.sum_sub_distrib] at hmid
  have hn' : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hK : ((K : ℝ) + K) / n = 2 * K / n := by ring
  rw [abs_le] at hmid ⊢
  constructor
  · have : (n : ℝ)⁻¹ * (∑ u ∈ range (n - 2 * K), a (u + K)) -
        (n : ℝ)⁻¹ * ∑ u ∈ range (n - 2 * K), ρ.real {ξ | window (2 * K) u ξ ∈ PGc K r' c0} ≥
        -((n : ℝ)⁻¹ * ∑ u ∈ range (n - 2 * K), ρ.real {ξ | window (2 * K) u ξ ∈ (PG K r')ᶜ}) := by
      rw [← mul_sub, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [hmid.1]) hn'
    have h2 : 2 * (K : ℝ) / n = (n : ℝ)⁻¹ * (2 * K) := by ring
    nlinarith [mul_nonneg hn' hb1', mul_nonneg hn' hb2']
  · have : (n : ℝ)⁻¹ * (∑ u ∈ range (n - 2 * K), a (u + K)) -
        (n : ℝ)⁻¹ * ∑ u ∈ range (n - 2 * K), ρ.real {ξ | window (2 * K) u ξ ∈ PGc K r' c0} ≤
        ((n : ℝ)⁻¹ * ∑ u ∈ range (n - 2 * K), ρ.real {ξ | window (2 * K) u ξ ∈ (PG K r')ᶜ}) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith [hmid.2]) hn'
    have h2 : 2 * (K : ℝ) / n = (n : ℝ)⁻¹ * (2 * K) := by ring
    nlinarith [mul_nonneg hn' hb1', mul_nonneg hn' hb2',
      mul_le_mul_of_nonneg_left hb1 hn', mul_le_mul_of_nonneg_left hb2 hn']

end Internal.LocalLimit.Limit

end BipolarBusemann

end
