module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Renewal

/-!
# Linear approximation of the renewal function (packet IP3, step V3, normalisation)

For a skip-free step law `p` with `c = 2 ν₁ / σ²`, the renewal function satisfies
`|U m - c m| ≤ ε m + K_ε` for all `m` (`exists_abs_renewalU_sub_le`), the quantitative form of
`U m / m → c` (F5(e)), used to replace `U(x_n + L)/U(x_n)` by `(x_n + L)/x_n` in `L¹`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace BipolarBusemann.Infrastructure.Walk.Cond

open BipolarBusemann.Infrastructure.Walk.Fluct

variable {p : MeasureTheory.Measure ℤ} [SkipFreeStepLaw p]

/-- The renewal constant `c_U = 2 ν₁ / σ²`. -/
def renewalConst (p : MeasureTheory.Measure ℤ) : ℝ := 2 * upProb p / stepVar p

theorem renewalConst_pos : 0 < renewalConst p := by
  have h1 := SkipFreeStepLaw.upProb_pos (p := p)
  have h2 := SkipFreeStepLaw.stepVar_pos (p := p)
  unfold renewalConst; positivity

theorem renewalConst_mul_add_one_le (x : ℕ) : renewalConst p * ((x : ℝ) + 1) ≤ renewalU p x := by
  have h := add_one_div_mean_le_renewalU (p := p) x
  have e : ((x : ℝ) + 1) / (stepVar p / (2 * upProb p)) = renewalConst p * ((x : ℝ) + 1) := by
    unfold renewalConst
    have := SkipFreeStepLaw.stepVar_pos (p := p)
    have := SkipFreeStepLaw.upProb_pos (p := p)
    field_simp
  rwa [e] at h

theorem tendsto_renewalU_div_const :
    Tendsto (fun x : ℕ => renewalU p x / x) atTop (𝓝 (renewalConst p)) :=
  tendsto_renewalU_div_atTop

/-- **Quantitative form of F5(e).**  For every `ε > 0` there is `K` with
`|U m - c_U m| ≤ ε m + K` for all `m`. -/
theorem exists_abs_renewalU_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ m : ℕ, |renewalU p m - renewalConst p * m| ≤ ε * m + K := by
  have h := Metric.tendsto_atTop.1 (tendsto_renewalU_div_const (p := p)) ε hε
  obtain ⟨M, hM⟩ := h
  refine ⟨(M : ℝ) + 1 + renewalConst p * M, fun m => ?_⟩
  have hc := renewalConst_pos (p := p)
  by_cases hm : M ≤ m
  · have hm0 : (0 : ℝ) < m ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact Or.inr h0
      · exact Or.inl (by exact_mod_cast h0)
    rcases hm0 with hm0 | rfl
    · have := hM m hm
      rw [Real.dist_eq] at this
      have h2 : |renewalU p m - renewalConst p * m| = |renewalU p m / m - renewalConst p| * m := by
        rw [← abs_of_pos hm0, ← abs_mul, abs_of_pos hm0]
        congr 1
        field_simp
      rw [h2]
      have : |renewalU p m / m - renewalConst p| * m ≤ ε * m :=
        mul_le_mul_of_nonneg_right this.le hm0.le
      have hK : 0 ≤ (M : ℝ) + 1 + renewalConst p * M := by positivity
      linarith
    · simp [renewalU_zero]
      have : 0 ≤ renewalConst p * M := by positivity
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith
  · push Not at hm
    have h1 := renewalU_le (p := p) m
    have h2 := one_le_renewalU (p := p) m
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast hm.le
    have h3 : 0 ≤ ε * m := by positivity
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hmM hc.le]
    · nlinarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) m)]

end BipolarBusemann.Infrastructure.Walk.Cond
