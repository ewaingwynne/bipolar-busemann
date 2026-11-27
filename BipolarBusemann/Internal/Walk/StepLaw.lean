/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Infrastructure.Walk.Fluct.Basic
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Drift

/-!
# The frozen step law is a `SkipFreeStepLaw`, with `RStepData`

For every `W : Weights`, the law `W.nu.map Lstep` of the first coordinate of a step satisfies the
generic hypotheses (H1)-(H2) of the fluctuation theory (`instSkipFreeStepLawNuMap`), and
`(W.nu, Lstep, Rstep)` satisfies `RStepData` (`rstepData_nu`) together with the `(2 + η)`-moment of
`Rstep` (`integrable_Rstep_moment`).  These are the paper's (1.3)-(1.5) and (1.9): the ingredients
are `sum_left`, `sum_right` and `moment`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

/-- A moment majorant: `1` on `east`, `(x+1)^(2+η) + (y+1)^(2+η)` on `face x y`. -/
def mom (η : ℝ) : Step → ℝ≥0∞
  | .east => 1
  | .face x y => ((x : ℝ≥0∞) + 1) ^ (2 + η) + ((y : ℝ≥0∞) + 1) ^ (2 + η)

theorem natPred_cast_add_one (n : ℕ+) : ((n.natPred : ℕ) : ℝ≥0∞) + 1 = ((n : ℕ) : ℝ≥0∞) := by
  exact_mod_cast congrArg Nat.cast (PNat.natPred_add_one n)

theorem mom_facePair (η : ℝ) (p : ℕ+ × ℕ+) :
    mom η (facePair p) = ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + η) + ((p.1 : ℕ) : ℝ≥0∞) ^ (2 + η) := by
  simp only [mom, facePair, natPred_cast_add_one]

section

variable (W : Weights)

theorem lintegral_mom_lt_top : ∫⁻ s, mom W.η s ∂W.nu < ⊤ := by
  rw [lintegral_nu]
  refine ENNReal.mul_lt_top (c_ne_top W).lt_top ?_
  refine ENNReal.add_lt_top.2 ⟨by simp [mom], ?_⟩
  refine lt_of_le_of_lt (le_of_eq ?_) W.moment
  refine tsum_congr fun p => ?_
  rw [mom_facePair, mul_comm, add_comm]

theorem integrable_of_le_mom (f : Step → ℝ) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ s, ‖f s‖ₑ ≤ K * mom W.η s) : Integrable f W.nu := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  rw [lintegral_const_mul' _ _ hK]
  exact ENNReal.mul_lt_top hK.lt_top (lintegral_mom_lt_top W)

end

/-! ### Elementary bounds -/

theorem sq_le_succ_rpow {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    ((n : ℝ≥0∞) + 1) ^ 2 ≤ ((n : ℝ≥0∞) + 1) ^ (2 + η) := by
  have h1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) + 1 := le_add_self
  have := ENNReal.rpow_le_rpow_of_exponent_le h1 (show (2 : ℝ) ≤ 2 + η by linarith)
  simpa [ENNReal.rpow_two] using this

theorem le_succ_rpow {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    (n : ℝ≥0∞) ≤ ((n : ℝ≥0∞) + 1) ^ (2 + η) := by
  have h1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) + 1 := le_add_self
  have := ENNReal.rpow_le_rpow_of_exponent_le h1 (show (1 : ℝ) ≤ 2 + η by linarith)
  rw [ENNReal.rpow_one] at this
  exact le_add_right le_rfl |>.trans this

theorem sq_le_succ_rpow' {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    (n : ℝ≥0∞) ^ 2 ≤ ((n : ℝ≥0∞) + 1) ^ (2 + η) :=
  (pow_le_pow_left' le_self_add 2).trans (sq_le_succ_rpow hη n)

theorem mul_succ_le {η : ℝ} (hη : 0 ≤ η) (x y : ℕ) :
    (y : ℝ≥0∞) * ((x : ℝ≥0∞) + 1) ≤
      ((x : ℝ≥0∞) + 1) ^ (2 + η) + ((y : ℝ≥0∞) + 1) ^ (2 + η) := by
  have h : (y : ℝ≥0∞) * ((x : ℝ≥0∞) + 1) ≤ ((x : ℝ≥0∞) + 1) ^ 2 + ((y : ℝ≥0∞) + 1) ^ 2 := by
    have : y * (x + 1) ≤ (x + 1) ^ 2 + (y + 1) ^ 2 := by nlinarith
    exact_mod_cast this
  exact h.trans (add_le_add (sq_le_succ_rpow hη x) (sq_le_succ_rpow hη y))

/-! ### Integrability and the centring identities -/

theorem enorm_nat_add_one (n : ℕ) : ‖(n : ℝ) + 1‖ₑ = (n : ℝ≥0∞) + 1 := by
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.enorm_natCast]
  push_cast; rfl

theorem enorm_nat_rpow (n : ℕ) {p : ℝ} (hp : 0 ≤ p) : ‖(n : ℝ) ^ p‖ₑ = (n : ℝ≥0∞) ^ p := by
  rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (Nat.cast_nonneg n) p),
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hp, ENNReal.ofReal_natCast]

section

variable (W : Weights)

theorem integrable_Lstep_sq : Integrable (fun s => ((Lstep s : ℤ) : ℝ) ^ 2) W.nu := by
  refine integrable_of_le_mom W _ (K := 1) ENNReal.one_ne_top fun s => ?_
  cases s with
  | east => simp [mom]
  | face x y =>
    simp only [Lstep_face, mom, enorm_pow, Int.cast_neg, Int.cast_natCast, enorm_neg,
      Real.enorm_natCast, one_mul]
    exact (sq_le_succ_rpow' W.η_pos.le x).trans le_self_add

theorem integrable_Lstep : Integrable (fun s => ((Lstep s : ℤ) : ℝ)) W.nu := by
  refine integrable_of_le_mom W _ (K := 1) ENNReal.one_ne_top fun s => ?_
  cases s with
  | east => simp [mom]
  | face x y =>
    simp only [Lstep_face, mom, Int.cast_neg, Int.cast_natCast, enorm_neg, Real.enorm_natCast,
      one_mul]
    exact (le_succ_rpow W.η_pos.le x).trans le_self_add

theorem integrable_Rstep : Integrable (fun s => ((Rstep s : ℤ) : ℝ)) W.nu := by
  refine integrable_of_le_mom W _ (K := 1) ENNReal.one_ne_top fun s => ?_
  cases s with
  | east => simp [mom]
  | face x y =>
    simp only [Rstep_face, mom, Int.cast_natCast, Real.enorm_natCast, one_mul]
    exact (le_succ_rpow W.η_pos.le y).trans le_add_self

theorem integrable_Rstep_moment :
    Integrable (fun s => |((Rstep s : ℤ) : ℝ)| ^ (2 + W.η)) W.nu := by
  refine integrable_of_le_mom W _ (K := 1) ENNReal.one_ne_top fun s => ?_
  cases s with
  | east => simp [mom]
  | face x y =>
    have hp : 0 ≤ 2 + W.η := by linarith [W.η_pos]
    have h1 : (y : ℝ≥0∞) ^ (2 + W.η) ≤ ((y : ℝ≥0∞) + 1) ^ (2 + W.η) :=
      ENNReal.rpow_le_rpow le_self_add hp
    simp only [Rstep_face, mom, Int.cast_natCast, Nat.abs_cast, one_mul]
    rw [enorm_nat_rpow y hp]
    exact h1.trans le_add_self

theorem integrable_cD :
    Integrable (fun s => |((Rstep s : ℤ) : ℝ)| * (|((Lstep s : ℤ) : ℝ)| + 1)) W.nu := by
  refine integrable_of_le_mom W _ (K := 2) (by simp) fun s => ?_
  cases s with
  | east =>
    simp only [Rstep_east, Lstep_east, mom, mul_one]
    norm_num [Real.enorm_eq_ofReal_abs]
  | face x y =>
    have := (mul_succ_le W.η_pos.le x y).trans
      (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    simp only [Rstep_face, Lstep_face, mom, Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast,
      enorm_mul, enorm_nat_add_one, Real.enorm_natCast]
    exact this

theorem lintegral_ofReal_Lstep : ∫⁻ s, ENNReal.ofReal ((Lstep s : ℤ) : ℝ) ∂W.nu = W.c := by
  rw [lintegral_nu]
  have : ∀ p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞) *
      ENNReal.ofReal ((Lstep (facePair p) : ℤ) : ℝ) = 0 := fun p => by
    simp [facePair, ENNReal.ofReal_of_nonpos]
  simp [this]

theorem lintegral_ofReal_neg_Lstep :
    ∫⁻ s, ENNReal.ofReal (-((Lstep s : ℤ) : ℝ)) ∂W.nu = W.c := by
  rw [lintegral_nu]
  have : ∀ p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞) *
      ENNReal.ofReal (-((Lstep (facePair p) : ℤ) : ℝ)) =
        ((p.2.natPred : ℕ) : ℝ≥0∞) * (W.ω p.1 p.2 : ℝ≥0∞) := fun p => by
    simp [facePair, mul_comm]
  simp only [this]
  have h : ∑' p : ℕ+ × ℕ+, ((p.2.natPred : ℕ) : ℝ≥0∞) * (W.ω p.1 p.2 : ℝ≥0∞) = 1 := W.sum_right
  rw [h]
  have h0 : ENNReal.ofReal (-1) = 0 := ENNReal.ofReal_of_nonpos (by norm_num)
  simp [h0]

theorem lintegral_ofReal_Rstep : ∫⁻ s, ENNReal.ofReal ((Rstep s : ℤ) : ℝ) ∂W.nu = W.c := by
  rw [lintegral_nu]
  have : ∀ p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞) *
      ENNReal.ofReal ((Rstep (facePair p) : ℤ) : ℝ) =
        ((p.1.natPred : ℕ) : ℝ≥0∞) * (W.ω p.1 p.2 : ℝ≥0∞) := fun p => by
    simp [facePair, mul_comm]
  simp only [this]
  have h : ∑' p : ℕ+ × ℕ+, ((p.1.natPred : ℕ) : ℝ≥0∞) * (W.ω p.1 p.2 : ℝ≥0∞) = 1 := W.sum_left
  rw [h]
  have h0 : ENNReal.ofReal (-1) = 0 := ENNReal.ofReal_of_nonpos (by norm_num)
  simp [h0]

theorem lintegral_ofReal_neg_Rstep :
    ∫⁻ s, ENNReal.ofReal (-((Rstep s : ℤ) : ℝ)) ∂W.nu = W.c := by
  rw [lintegral_nu]
  have : ∀ p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞) *
      ENNReal.ofReal (-((Rstep (facePair p) : ℤ) : ℝ)) = 0 := fun p => by
    simp [facePair, ENNReal.ofReal_of_nonpos]
  simp [this]

/-- **(1.4), left**: the frozen step law has zero mean in the first coordinate. -/
theorem integral_Lstep : ∫ s, ((Lstep s : ℤ) : ℝ) ∂W.nu = 0 := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_Lstep W),
    lintegral_ofReal_Lstep, lintegral_ofReal_neg_Lstep, sub_self]

/-- **(1.4), right**: the frozen step law has zero mean in the second coordinate. -/
theorem integral_Rstep : ∫ s, ((Rstep s : ℤ) : ℝ) ∂W.nu = 0 := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_Rstep W),
    lintegral_ofReal_Rstep, lintegral_ofReal_neg_Rstep, sub_self]

/-! ### The instances -/

theorem measurable_Lstep : Measurable Lstep := measurable_of_countable _

theorem measurable_Rstep : Measurable Rstep := measurable_of_countable _

instance instSkipFreeStepLawNuMap (W : Weights) : SkipFreeStepLaw (W.nu.map Lstep) where
  measure_univ := by
    rw [Measure.map_apply measurable_Lstep MeasurableSet.univ]
    simp
  ae_le_one := by
    rw [ae_map_iff measurable_Lstep.aemeasurable (.of_discrete)]
    refine Filter.Eventually.of_forall fun s => ?_
    cases s <;> simp
  pos_one := by
    rw [Measure.map_apply measurable_Lstep (measurableSet_singleton _)]
    refine lt_of_lt_of_le ?_ (measure_mono (s := {Step.east}) (fun s hs => ?_))
    · rw [nu_singleton]; exact c_pos W
    · simp only [Set.mem_singleton_iff] at hs
      subst hs; simp
  integrable_sq := by
    rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      measurable_Lstep.aemeasurable]
    exact integrable_Lstep_sq W
  integral_id := by
    rw [integral_map measurable_Lstep.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    exact integral_Lstep W

/-- `(W.nu, Lstep, Rstep)` satisfies the generic `RStepData` hypotheses (the paper's (1.4)-(1.5)). -/
theorem rstepData_nu (W : Weights) : RStepData W.nu Lstep Rstep where
  eq_one_iff s := by cases s <;> simp <;> omega
  nonneg s h := by cases s <;> simp_all
  integrable_rstep := integrable_Rstep W
  integral_rstep := integral_Rstep W
  integrable_cD := integrable_cD W

end

end BipolarBusemann.Internal.Walk
