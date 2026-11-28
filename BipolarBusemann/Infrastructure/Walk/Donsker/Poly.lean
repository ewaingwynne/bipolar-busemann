module

public import BipolarBusemann.Infrastructure.Walk.Donsker.Osc
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The polygonal (linearly interpolated) rescaled walk

For an increment sequence `a : ℕ → ℝ`, the polygonal path `polyFun a n` interpolates linearly the
points `(j / n, n^{-1/2} ∑_{i < j} a i)`.  It is written as
`t ↦ n^{-1/2} ∑_{i < ⌈n t⌉} a i · clamp(n t - i)`, with `clamp x = max 0 (min 1 x)`.

Main results: continuity (`continuous_polyFun`), the comparison with the step path
`polyFun_sub_walk_le`, a Lipschitz bound on `{n t ≤ N}` (`abs_polyFun_sub_le`), and the planar
path `polyWalk X Y n ω : C(ℝ≥0, ℝ × ℝ)` with measurability in `ω` (`measurable_polyWalk`).
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

/-- Clamp to `[0, 1]`. -/
@[expose] def unitClamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem unitClamp_lipschitz : LipschitzWith 1 unitClamp := by
  have h1 : LipschitzWith 1 (fun x : ℝ ↦ min 1 x) := by
    simpa using (LipschitzWith.id (α := ℝ)).const_min 1
  have h := h1.const_max 0
  exact h

theorem continuous_unitClamp : Continuous unitClamp := unitClamp_lipschitz.continuous

theorem unitClamp_of_nonpos {x : ℝ} (hx : x ≤ 0) : unitClamp x = 0 := by
  simp [unitClamp, hx]

theorem unitClamp_of_one_le {x : ℝ} (hx : 1 ≤ x) : unitClamp x = 1 := by
  simp [unitClamp, hx]

theorem unitClamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : unitClamp x = x := by
  simp [unitClamp, h0, h1]

theorem unitClamp_nonneg (x : ℝ) : 0 ≤ unitClamp x := le_max_left _ _

theorem unitClamp_le_one (x : ℝ) : unitClamp x ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- The polygonal rescaled walk of the increments `a`. -/
@[expose] noncomputable def polyFun (a : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌈(n : ℝ) * t⌉₊, a i * unitClamp ((n : ℝ) * t - i)

variable {a : ℕ → ℝ} {n : ℕ} {t s : ℝ}

theorem polyFun_eq_sum {N : ℕ} (h : (n : ℝ) * t ≤ N) :
    polyFun a n t = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range N, a i * unitClamp ((n : ℝ) * t - i) := by
  unfold polyFun
  congr 1
  refine Finset.sum_subset (Finset.range_subset_range.2 (Nat.ceil_le.2 h)) fun i hi hi' ↦ ?_
  simp only [Finset.mem_range, not_lt] at hi'
  have : (n : ℝ) * t ≤ i := (Nat.le_ceil _).trans (by exact_mod_cast hi')
  rw [unitClamp_of_nonpos (by linarith), mul_zero]

theorem continuous_polyFun (a : ℕ → ℝ) (n : ℕ) : Continuous (polyFun a n) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  set N := ⌈(n : ℝ) * t⌉₊ + 1 with hN
  have hcont : Continuous fun t : ℝ ↦
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range N, a i * unitClamp ((n : ℝ) * t - i) := by
    have := continuous_unitClamp
    fun_prop
  refine hcont.continuousAt.congr ?_
  have hlt : (n : ℝ) * t < N := by
    have := Nat.le_ceil ((n : ℝ) * t)
    rw [hN]; push_cast; linarith
  have hopen : ∀ᶠ t' in 𝓝 t, (n : ℝ) * t' < N :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const hlt
  filter_upwards [hopen] with t' ht'
  exact (polyFun_eq_sum ht'.le).symm

theorem polyFun_zero (a : ℕ → ℝ) (n : ℕ) : polyFun a n 0 = 0 := by simp [polyFun]

theorem polyFun_eq_floor (ht : 0 ≤ t) :
    polyFun a n t = (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range ⌊(n : ℝ) * t⌋₊, a i +
      ((n : ℝ) * t - ⌊(n : ℝ) * t⌋₊) * a ⌊(n : ℝ) * t⌋₊) := by
  have hu : 0 ≤ (n : ℝ) * t := by positivity
  set f := ⌊(n : ℝ) * t⌋₊ with hf
  have hlt : (n : ℝ) * t < f + 1 := Nat.lt_floor_add_one _
  have hge : (f : ℝ) ≤ (n : ℝ) * t := Nat.floor_le hu
  rw [polyFun_eq_sum (N := f + 1) (by push_cast; exact hlt.le), Finset.sum_range_succ]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have : (i : ℝ) + 1 ≤ f := by exact_mod_cast Finset.mem_range.1 hi
    rw [unitClamp_of_one_le (by linarith), mul_one]
  · rw [unitClamp_of_mem (by linarith) (by linarith)]; ring

/-- The polygonal path differs from the step path by at most one increment. -/
theorem polyFun_sub_walk_le (ht : 0 ≤ t) :
    |polyFun a n t - (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * t⌋₊, a i| ≤
      (√(n : ℝ))⁻¹ * |a ⌊(n : ℝ) * t⌋₊| := by
  have hu : 0 ≤ (n : ℝ) * t := by positivity
  have hlt : (n : ℝ) * t < ⌊(n : ℝ) * t⌋₊ + 1 := Nat.lt_floor_add_one _
  have hge : ((⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * t := Nat.floor_le hu
  rw [polyFun_eq_floor ht]
  have : (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range ⌊(n : ℝ) * t⌋₊, a i +
      ((n : ℝ) * t - ⌊(n : ℝ) * t⌋₊) * a ⌊(n : ℝ) * t⌋₊) -
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * t⌋₊, a i =
      (√(n : ℝ))⁻¹ * (((n : ℝ) * t - ⌊(n : ℝ) * t⌋₊) * a ⌊(n : ℝ) * t⌋₊) := by ring
  rw [this, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(n : ℝ))⁻¹), abs_mul,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) * t - ⌊(n : ℝ) * t⌋₊)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (n : ℝ) * t - ⌊(n : ℝ) * t⌋₊ ≤ 1 := by linarith
  nlinarith [abs_nonneg (a ⌊(n : ℝ) * t⌋₊)]

theorem inv_sqrt_mul_nat (n : ℕ) : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
  rcases eq_or_ne (√(n : ℝ)) 0 with h | h
  · have : (n : ℝ) = 0 := by simpa using h
    rw [this]; simp
  · have h2 : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    calc (√(n : ℝ))⁻¹ * (n : ℝ) = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ)) := by rw [← h2]
      _ = √(n : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- A Lipschitz bound for the polygonal path where `n t, n s ≤ N`. -/
theorem abs_polyFun_sub_le {N : ℕ} (ht : (n : ℝ) * t ≤ N) (hs : (n : ℝ) * s ≤ N) :
    |polyFun a n t - polyFun a n s| ≤ √(n : ℝ) * (∑ i ∈ Finset.range N, |a i|) * |t - s| := by
  rw [polyFun_eq_sum ht, polyFun_eq_sum hs, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsq : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hsq]
  have hterm : ∀ i ∈ Finset.range N, |a i * unitClamp ((n : ℝ) * t - i) -
      a i * unitClamp ((n : ℝ) * s - i)| ≤ |a i| * ((n : ℝ) * |t - s|) := by
    intro i _
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := unitClamp_lipschitz.dist_le_mul ((n : ℝ) * t - i) ((n : ℝ) * s - i)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at this
    refine this.trans (le_of_eq ?_)
    rw [show (n : ℝ) * t - i - ((n : ℝ) * s - i) = (n : ℝ) * (t - s) by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]
  calc (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range N, (a i * unitClamp ((n : ℝ) * t - i) -
        a i * unitClamp ((n : ℝ) * s - i))|
      ≤ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range N, |a i| * ((n : ℝ) * |t - s|) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hterm)) hsq
    _ = √(n : ℝ) * (∑ i ∈ Finset.range N, |a i|) * |t - s| := by
        rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc]
        have := inv_sqrt_mul_nat n
        calc (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range N, |a i|) * (n : ℝ) * |t - s|
            = ((√(n : ℝ))⁻¹ * (n : ℝ)) * (∑ i ∈ Finset.range N, |a i|) * |t - s| := by ring
          _ = _ := by rw [this]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The polygonal planar path of the increment pairs `(X i ω, Y i ω)`, as a continuous map
on `ℝ≥0`. -/
@[expose] noncomputable def polyWalk (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : C(ℝ≥0, ℝ × ℝ) where
  toFun t := (polyFun (fun i ↦ X i ω) n (t : ℝ), polyFun (fun i ↦ Y i ω) n (t : ℝ))
  continuous_toFun :=
    ((continuous_polyFun _ n).comp NNReal.continuous_coe).prodMk
      ((continuous_polyFun _ n).comp NNReal.continuous_coe)

theorem polyWalk_apply (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    polyWalk X Y n ω t =
      (polyFun (fun i ↦ X i ω) n (t : ℝ), polyFun (fun i ↦ Y i ω) n (t : ℝ)) := rfl

theorem polyWalk_zero (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : polyWalk X Y n ω 0 = 0 := by
  simp [polyWalk_apply, polyFun_zero]

theorem measurable_polyFun {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) (t : ℝ) :
    Measurable fun ω ↦ polyFun (fun i ↦ X i ω) n t := by
  unfold polyFun
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
  exact (hX i).mul_const _

theorem measurable_polyWalk {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (n : ℕ) : Measurable (polyWalk X Y n) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_
  exact (measurable_polyFun hX n t).prodMk (measurable_polyFun hY n t)

end BipolarBusemann.Infrastructure.Walk.Donsker
