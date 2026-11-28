module

public import BipolarBusemann.Infrastructure.Walk.Donsker.ConvStepAux
public import BipolarBusemann.Infrastructure.Walk.Donsker.Poly

/-!
# Step and polygonal paths as continuous functions of the increment sequence

For `a : ℕ → ℝ × ℝ` (product topology) and `n : ℕ`, the step path `stepPair n a` and the polygonal
path `polyPair n a` are paths `ℝ≥0 → ℝ × ℝ`; the maps `a ↦ ofFun (stepPair n a)` and
`a ↦ ofFun (polyPair n a)` into `CompactUniformPaths` are continuous.  This is the measurability
mechanism for the step path in the (non-separable) carrier of Lemma 3.11.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

/-- The step path `t ↦ n^{-1/2} (∑_{i < ⌊n t⌋} a i)` of a planar increment sequence. -/
@[expose] noncomputable def stepPair (n : ℕ) (a : ℕ → ℝ × ℝ) (t : ℝ≥0) : ℝ × ℝ :=
  ((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, (a i).1,
   (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, (a i).2)

/-- The polygonal path of a planar increment sequence. -/
@[expose] noncomputable def polyPair (n : ℕ) (a : ℕ → ℝ × ℝ) (t : ℝ≥0) : ℝ × ℝ :=
  (polyFun (fun i ↦ (a i).1) n (t : ℝ), polyFun (fun i ↦ (a i).2) n (t : ℝ))

theorem abs_weighted_sum_sub_le (w x y : ℕ → ℝ) (M : ℕ) {η c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ i, |w i| ≤ 1) (h : ∀ i < M, |x i - y i| < η) :
    |c * ∑ i ∈ Finset.range M, w i * x i - c * ∑ i ∈ Finset.range M, w i * y i| ≤
      c * (M * η) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  calc |∑ i ∈ Finset.range M, (w i * x i - w i * y i)|
      ≤ ∑ i ∈ Finset.range M, |w i * x i - w i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range M, η := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [← mul_sub, abs_mul]
        have := h i (Finset.mem_range.1 hi)
        calc |w i| * |x i - y i| ≤ 1 * |x i - y i| :=
              mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
          _ ≤ η := by rw [one_mul]; exact this.le
    _ = M * η := by simp

/-- The generic local estimate, with weights bounded by one. -/
theorem local_estimate (n M : ℕ) (a b : ℕ → ℝ × ℝ) {η : ℝ} (w : ℕ → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (h : ∀ i < M, dist (a i) (b i) < η) :
    dist ((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range M, w i * (a i).1,
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range M, w i * (a i).2)
      ((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range M, w i * (b i).1,
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range M, w i * (b i).2) ≤ (√(n : ℝ))⁻¹ * (M * η) := by
  have hc : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · exact abs_weighted_sum_sub_le _ _ _ M hc hw fun i hi ↦
      lt_of_le_of_lt (by simpa [Real.dist_eq] using (Prod.dist_eq (x := a i) (y := b i) ▸
        le_max_left (dist (a i).1 (b i).1) (dist (a i).2 (b i).2))) (h i hi)
  · exact abs_weighted_sum_sub_le _ _ _ M hc hw fun i hi ↦
      lt_of_le_of_lt (by simpa [Real.dist_eq] using (Prod.dist_eq (x := a i) (y := b i) ▸
        le_max_right (dist (a i).1 (b i).1) (dist (a i).2 (b i).2))) (h i hi)

theorem floor_le_mul_of_le {n N : ℕ} {t : ℝ≥0} (ht : t ≤ N) : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n * N := by
  have : (n : ℝ) * (t : ℝ) ≤ ((n * N : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (Nat.cast_nonneg n)
  exact Nat.floor_le_of_le this

theorem continuous_stepPair (n : ℕ) :
    Continuous fun a : ℕ → ℝ × ℝ ↦ (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (stepPair n a) :
      CompactUniformPaths) := by
  refine continuous_ofFun_of_local fun N ↦ ⟨n * N, fun ε hε ↦ ?_⟩
  set c : ℝ := (√(n : ℝ))⁻¹ * ((n * N : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨ε / (c + 1), by positivity, fun a b hab t ht ↦ ?_⟩
  set M := n * N
  have hfl := floor_le_mul_of_le (n := n) ht
  set w : ℕ → ℝ := fun i ↦ if i < ⌊(n : ℝ) * (t : ℝ)⌋₊ then 1 else 0 with hw
  have hwb : ∀ i, |w i| ≤ 1 := fun i ↦ by by_cases h : i < ⌊(n : ℝ) * (t : ℝ)⌋₊ <;> simp [hw, h]
  have hsum : ∀ x : ℕ → ℝ, ∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, x i =
      ∑ i ∈ Finset.range M, w i * x i := by
    intro x
    simp only [hw, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have := local_estimate n M a b w hwb hab
  simp only [stepPair, hsum] at *
  refine lt_of_le_of_lt this ?_
  rw [← mul_assoc]
  calc (√(n : ℝ))⁻¹ * (M : ℝ) * (ε / (c + 1)) = c * (ε / (c + 1)) := by rw [hc]
    _ < ε := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]
      nlinarith

theorem continuous_polyPair (n : ℕ) :
    Continuous fun a : ℕ → ℝ × ℝ ↦ (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (polyPair n a) :
      CompactUniformPaths) := by
  refine continuous_ofFun_of_local fun N ↦ ⟨n * N, fun ε hε ↦ ?_⟩
  set c : ℝ := (√(n : ℝ))⁻¹ * ((n * N : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨ε / (c + 1), by positivity, fun a b hab t ht ↦ ?_⟩
  set M := n * N
  have hnt : (n : ℝ) * (t : ℝ) ≤ (M : ℝ) := by
    simp only [M]; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (Nat.cast_nonneg n)
  set w : ℕ → ℝ := fun i ↦ unitClamp ((n : ℝ) * (t : ℝ) - i) with hw
  have hwb : ∀ i, |w i| ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg (unitClamp_nonneg _)]; exact unitClamp_le_one _
  have hsum : ∀ x : ℕ → ℝ, polyFun x n (t : ℝ) =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range M, w i * x i := by
    intro x
    rw [polyFun_eq_sum hnt]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have := local_estimate n M a b w hwb hab
  simp only [polyPair, hsum] at *
  refine lt_of_le_of_lt this ?_
  rw [← mul_assoc]
  calc (√(n : ℝ))⁻¹ * (M : ℝ) * (ε / (c + 1)) = c * (ε / (c + 1)) := by rw [hc]
    _ < ε := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]
      nlinarith

end BipolarBusemann.Infrastructure.Walk.Donsker
