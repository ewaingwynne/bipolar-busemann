/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu

/-!
# Basic facts on the frozen step space `Step` and the step law `W.nu`

* `Countable Step`, `MeasurableSingletonClass Step`;
* the coordinates `Lstep s = (s.vec).1` and `Rstep s = (s.vec).2`;
* the reindexing `stepEquiv : Unit ⊕ (ℕ+ × ℕ+) ≃ Step` matching the weights `ω a b` with the steps
  `face (b - 1) (a - 1)` (`ν(-x, y) = c · ω_{y+1, x+1}`);
* `∫⁻ f dν = c · (f east + ∑' (a,b), ω a b · f (face (b-1) (a-1)))` (`lintegral_nu`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

/-- The injection of `Step` into `Option (ℕ × ℕ)`. -/
def stepCode : Step → Option (ℕ × ℕ)
  | .east => none
  | .face x y => some (x, y)

theorem stepCode_injective : Function.Injective stepCode := by
  intro s t h
  cases s <;> cases t <;> simp_all [stepCode]

instance instCountableStep : Countable Step := stepCode_injective.countable

instance instMeasurableSingletonClassStep : MeasurableSingletonClass Step :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The first coordinate `L` of a step. -/
def Lstep (s : Step) : ℤ := s.vec.1

/-- The second coordinate `R` of a step. -/
def Rstep (s : Step) : ℤ := s.vec.2

@[simp] theorem Lstep_east : Lstep .east = 1 := rfl
@[simp] theorem Rstep_east : Rstep .east = -1 := rfl
@[simp] theorem Lstep_face (x y : ℕ) : Lstep (.face x y) = -(x : ℤ) := rfl
@[simp] theorem Rstep_face (x y : ℕ) : Rstep (.face x y) = (y : ℤ) := rfl

/-- The step `face (b - 1) (a - 1)` indexed by the weight pair `(a, b)`. -/
def facePair (p : ℕ+ × ℕ+) : Step := .face p.2.natPred p.1.natPred

/-- The reindexing `Unit ⊕ (ℕ+ × ℕ+) ≃ Step`. -/
def stepEquiv : Unit ⊕ (ℕ+ × ℕ+) ≃ Step where
  toFun o := o.elim (fun _ => .east) facePair
  invFun s := match s with
    | .east => Sum.inl ()
    | .face x y => Sum.inr (y.succPNat, x.succPNat)
  left_inv := by
    rintro (_ | ⟨a, b⟩)
    · rfl
    · simp [facePair]
  right_inv := by
    rintro (_ | ⟨x, y⟩)
    · rfl
    · simp [facePair]

section

variable (W : Weights)

/-- The total weight `∑ ω_{a,b}`. -/
def wsum : ℝ≥0∞ := ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞)

theorem wsum_ne_top : wsum W ≠ ⊤ := by
  refine ne_top_of_le_ne_top W.moment.ne ?_
  refine tsum_le_tsum fun p => ?_
  have h1 : (1 : ℝ≥0∞) ≤ ((p.1 : ℕ) : ℝ≥0∞) ^ (2 + W.η) := by
    refine ENNReal.one_le_rpow ?_ (by linarith [W.η_pos])
    exact_mod_cast p.1.pos
  calc (W.ω p.1 p.2 : ℝ≥0∞) = 1 * (W.ω p.1 p.2 : ℝ≥0∞) := (one_mul _).symm
    _ ≤ _ := by gcongr; exact le_self_add.trans' h1

theorem c_mul_one_add : W.c * (1 + wsum W) = 1 :=
  ENNReal.inv_mul_cancel (by simp) (by simpa [wsum] using wsum_ne_top W)

theorem c_pos : 0 < W.c := by
  unfold Weights.c
  exact ENNReal.inv_pos.2 (by simpa [wsum] using wsum_ne_top W)

theorem c_ne_top : W.c ≠ ⊤ := by
  intro h
  have := c_mul_one_add W
  rw [h] at this
  simp at this

theorem nuMass_east : W.nuMass .east = W.c := rfl

theorem nuMass_facePair (p : ℕ+ × ℕ+) : W.nuMass (facePair p) = W.c * (W.ω p.1 p.2 : ℝ≥0∞) := by
  simp [facePair, Weights.nuMass]

theorem nu_singleton (s : Step) : W.nu {s} = W.nuMass s := by
  unfold Weights.nu
  rw [Measure.sum_apply _ (measurableSet_singleton s)]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton s), smul_eq_mul]
  rw [tsum_eq_single s]
  · simp
  · intro t ht
    simp [Set.indicator, ht]

/-- `∫⁻ f dν = ∑' s, ν(s) f(s)`. -/
theorem lintegral_nu_tsum (f : Step → ℝ≥0∞) : ∫⁻ s, f s ∂W.nu = ∑' s, W.nuMass s * f s := by
  unfold Weights.nu
  rw [lintegral_sum_measure]
  refine tsum_congr fun s => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem tsum_step (g : Step → ℝ≥0∞) :
    ∑' s, g s = g .east + ∑' p : ℕ+ × ℕ+, g (facePair p) := by
  rw [← stepEquiv.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp [stepEquiv]

/-- **The integral against `ν`**:
`∫⁻ f dν = c (f(1,-1) + ∑_{a,b} ω_{a,b} f(-(b-1), a-1))`. -/
theorem lintegral_nu (f : Step → ℝ≥0∞) :
    ∫⁻ s, f s ∂W.nu =
      W.c * (f .east + ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞) * f (facePair p)) := by
  rw [lintegral_nu_tsum, tsum_step, nuMass_east]
  simp only [nuMass_facePair, mul_assoc]
  rw [ENNReal.tsum_mul_left, mul_add]

end

end BipolarBusemann.Internal.Walk
