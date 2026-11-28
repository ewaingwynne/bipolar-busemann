module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Tactic

/-!
# Discretisation of the oscillation of a path
-/

public section

namespace BipolarBusemann.Infrastructure.Walk.Donsker

/-- If on every block `[r m, (r+1) m]`, `r ≤ N / m + 1`, the sequence `R` moves by at most `y`
from the left endpoint of the block, then over any window of length at most `m` inside `[0, N]`
it moves by at most `3 y`. -/
theorem abs_sub_le_of_blocks (R : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (N : ℕ) {y : ℝ}
    (hbl : ∀ r ≤ N / m + 1, ∀ i ≤ m, |R (r * m + i) - R (r * m)| ≤ y)
    {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (hbm : b - a ≤ m) : |R b - R a| ≤ 3 * y := by
  have hy : 0 ≤ y := le_trans (abs_nonneg _) (hbl 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  obtain ⟨r, i, hi, rfl⟩ : ∃ r i, i < m ∧ a = r * m + i :=
    ⟨a / m, a % m, Nat.mod_lt _ hm, by rw [mul_comm]; exact (Nat.div_add_mod a m).symm⟩
  have hr : r ≤ N / m := by
    have : r * m ≤ N := by omega
    exact (Nat.le_div_iff_mul_le hm).2 this
  by_cases hcase : b ≤ r * m + m
  · have h1 := hbl r (by omega) (b - r * m) (by omega)
    have h2 := hbl r (by omega) i hi.le
    have e : r * m + (b - r * m) = b := by omega
    rw [e] at h1
    calc |R b - R (r * m + i)| = |(R b - R (r * m)) - (R (r * m + i) - R (r * m))| := by ring_nf
      _ ≤ |R b - R (r * m)| + |R (r * m + i) - R (r * m)| := abs_sub _ _
      _ ≤ 3 * y := by linarith
  · push_neg at hcase
    have e0 : (r + 1) * m = r * m + m := by ring
    have h1 := hbl (r + 1) (by omega) (b - (r + 1) * m) (by omega)
    have h2 := hbl r (by omega) m le_rfl
    have h3 := hbl r (by omega) i hi.le
    have e : (r + 1) * m + (b - (r + 1) * m) = b := by
      omega
    rw [e] at h1
    have e2 : r * m + m = (r + 1) * m := by ring
    rw [e2] at h2
    calc |R b - R (r * m + i)|
        = |(R b - R ((r + 1) * m)) + (R ((r + 1) * m) - R (r * m)) -
            (R (r * m + i) - R (r * m))| := by ring_nf
      _ ≤ |R b - R ((r + 1) * m)| + |R ((r + 1) * m) - R (r * m)| +
            |R (r * m + i) - R (r * m)| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ 3 * y := by linarith

/-- Discrete-to-continuous step: windows of real length `≤ δ` inside `[0, T]`, seen through the
step map `t ↦ ⌊n t⌋`, are windows of integer length `≤ ⌈n δ⌉` inside `[0, ⌊n T⌋]`. -/
theorem abs_sub_floor_le (R : ℕ → ℝ) {n : ℕ} {δ T : ℝ} (hδ : 0 < δ) (hn : 0 < n)
    {y : ℝ}
    (hbl : ∀ r ≤ ⌊(n : ℝ) * T⌋₊ / ⌈(n : ℝ) * δ⌉₊ + 1, ∀ i ≤ ⌈(n : ℝ) * δ⌉₊,
      |R (r * ⌈(n : ℝ) * δ⌉₊ + i) - R (r * ⌈(n : ℝ) * δ⌉₊)| ≤ y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (hd : t - s ≤ δ) :
    |R ⌊(n : ℝ) * t⌋₊ - R ⌊(n : ℝ) * s⌋₊| ≤ 3 * y := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : 0 < ⌈(n : ℝ) * δ⌉₊ := Nat.ceil_pos.2 (by positivity)
  refine abs_sub_le_of_blocks R hm ⌊(n : ℝ) * T⌋₊ hbl ?_ ?_ ?_
  · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst hnpos.le)
  · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left htT hnpos.le)
  · have h1 : (n : ℝ) * t < (⌊(n : ℝ) * s⌋₊ + ⌈(n : ℝ) * δ⌉₊ + 1 : ℕ) := by
      have a1 := Nat.lt_floor_add_one ((n : ℝ) * s)
      have a2 := Nat.le_ceil ((n : ℝ) * δ)
      push_cast
      nlinarith
    have h2 : ⌊(n : ℝ) * t⌋₊ < ⌊(n : ℝ) * s⌋₊ + ⌈(n : ℝ) * δ⌉₊ + 1 :=
      (Nat.floor_lt (mul_nonneg hnpos.le (hs.trans hst))).2 h1
    omega

end BipolarBusemann.Infrastructure.Walk.Donsker
