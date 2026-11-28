module

public import BipolarBusemann.Internal.Walk.ComparisonL1
public import BipolarBusemann.Internal.Walk.ComparisonDef

/-!
# The conditioned expectation as a weighted free expectation (packet IP3, formula (3.4))

For `G ≥ 0` continuous and a time grid `t`, `E^_x[G(condWalk W n x · (tⱼ))]` equals
`E[G(condWalk …) · densR]` under the free law `W.lawN` (`integral_Phat_condWalk`), where `densR` is the
prefix density `1{alive} U(x + L_N)/U(x)` with `N = ⌊n t_last⌋`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

theorem measurable_condWalk (n x : ℕ) (s : ℝ≥0) : Measurable fun ζ ↦ condWalk W n x ζ s := by
  unfold condWalk
  have hL : Measurable fun ζ : ℕ → Step ↦ ((Lsum Lstep ⌊(n : ℝ≥0) * s⌋₊ ζ : ℤ) : ℝ) :=
    (measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (measurable_Lsum Lstep _)
  have hR : Measurable fun ζ : ℕ → Step ↦ ((Lsum Rstep ⌊(n : ℝ≥0) * s⌋₊ ζ : ℤ) : ℝ) :=
    (measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (measurable_Lsum Rstep _)
  exact ((measurable_const.add hL).div_const _).prodMk (hR.div_const _)

theorem measurable_condWalkVec {k : ℕ} (n x : ℕ) (t : Fin (k + 1) → ℝ≥0) :
    Measurable fun ζ ↦ (fun j : Fin (k + 1) ↦ condWalk W n x ζ (t j)) :=
  measurable_pi_iff.2 fun j ↦ measurable_condWalk W n x (t j)

theorem condWalk_congr {n x N : ℕ} {s : ℝ≥0} (hs : ⌊(n : ℝ≥0) * s⌋₊ ≤ N) {ζ ζ' : ℕ → Step}
    (h : ∀ i < N, ζ i = ζ' i) : condWalk W n x ζ s = condWalk W n x ζ' s := by
  unfold condWalk
  rw [Lsum_congr hs h, Lsum_congr hs h]

/-- **(3.4) for the rescaled walk.** -/
theorem integral_Phat_condWalk {k : ℕ} (n x : ℕ) {t : Fin (k + 1) → ℝ≥0} (ht : Monotone t)
    {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) (hG0 : ∀ z, 0 ≤ G z) :
    ∫ ζ, G (fun j ↦ condWalk W n x ζ (t j)) ∂(Phat W.nu Lstep x) =
      ∫ ζ, G (fun j ↦ condWalk W n x ζ (t j)) *
        densR W.nu Lstep x ⌊(n : ℝ) * (t (Fin.last k) : ℝ)⌋₊ ζ ∂W.lawN := by
  have hm : Measurable fun ζ : ℕ → Step ↦ G (fun j ↦ condWalk W n x ζ (t j)) :=
    hG.measurable.comp (measurable_condWalkVec W n x t)
  have hdep : DepFun ⌊(n : ℝ) * (t (Fin.last k) : ℝ)⌋₊
      (fun ζ ↦ ENNReal.ofReal (G (fun j ↦ condWalk W n x ζ (t j)))) := by
    intro ζ ζ' h
    have : (fun j : Fin (k + 1) ↦ condWalk W n x ζ (t j)) =
        fun j ↦ condWalk W n x ζ' (t j) := by
      funext j
      refine condWalk_congr W ?_ h
      rw [floor_nnreal_mul]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast ht (Fin.le_last j))
        (Nat.cast_nonneg n))
    simp only [this]
  exact integral_Phat_eq_integral_mul_densR (q := W.nu) (lstep := Lstep) x _ (fun ζ ↦ hG0 _) hm hdep

end BipolarBusemann.Internal.Walk
