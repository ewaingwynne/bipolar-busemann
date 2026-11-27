/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Mirror.Class
public import BipolarBusemann.Frozen.Maps.Weights_massMn
public import BipolarBusemann.Frozen.Maps.Weights_lawMn
public import BipolarBusemann.Frozen.Maps.Weights_massMLR
public import BipolarBusemann.Frozen.Maps.Weights_lawMLR
public import BipolarBusemann.Frozen.Maps.MLR
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMLR
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Internal.KMSW.Cor26Main
public import BipolarBusemann.Frozen.Anchors.prop_2_11_exists

/-!
# Mirror symmetry of the weighted finite laws and of the cone probabilities (packets LL-C1, LL-C2)

* `Mirror.c_dual`: `W.dual.c = W.c`;
* `Mirror.massMn_dual`: `W.dual.massMn n r ℓ = W.massMn n ℓ r`;
* `Mirror.lawMn_dual`: `W.dual.lawMn n r ℓ = (W.lawMn n ℓ r).map mirrorClass`;
* `Mirror.massMLR_dual`, `Mirror.lawMLR_dual`: the same for `M_{ℓ,r}` (Definition 2.17);
* `Mirror.lawZ_coneEvent_dual`: `P_ν[E(n,ℓ,r)] = P_{ν*}[E(n,r,ℓ)]` (via Cor 2.6);
* `Mirror.prop_2_11_exists_pair`: the admissible sequence of `prop_2_11_exists` for `(W, ℓ, r)` is admissible
  for `(W.dual, r, ℓ)` with the same constants.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann

namespace Mirror

theorem c_dual (W : Weights) : W.dual.c = W.c := by
  unfold Weights.c
  congr 2
  exact (Equiv.prodComm ℕ+ ℕ+).tsum_eq (fun p : ℕ+ × ℕ+ => (W.ω p.1 p.2 : ℝ≥0∞))

theorem massMn_dual (W : Weights) (n ℓ r : ℕ) : W.dual.massMn n r ℓ = W.massMn n ℓ r := by
  unfold Weights.massMn
  rw [← (mirrorClassEquiv n ℓ r).tsum_eq]
  refine tsum_congr fun m => ?_
  change ((weight W.dual.ω (mirrorClass m) : ℝ≥0) : ℝ≥0∞) = _
  rw [weight_mirrorClass]

theorem lawMn_apply (W : Weights) (n ℓ r : ℕ) (s : Set (Mnlr n ℓ r)) :
    W.lawMn n ℓ r s = (W.massMn n ℓ r)⁻¹ * ∑' m, (weight W.ω m : ℝ≥0∞) * s.indicator 1 m := by
  have hs : MeasurableSet s := MeasurableSpace.measurableSet_top
  unfold Weights.lawMn
  rw [Measure.smul_apply, Measure.sum_apply _ hs, smul_eq_mul]
  congr 1
  refine tsum_congr fun m => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

theorem lawMn_dual (W : Weights) (n ℓ r : ℕ) :
    W.dual.lawMn n r ℓ = (W.lawMn n ℓ r).map (mirrorClass (n := n) (ℓ := ℓ) (r := r)) := by
  ext s hs
  have hm : Measurable (mirrorClass (n := n) (ℓ := ℓ) (r := r)) := fun _ _ =>
    MeasurableSpace.measurableSet_top
  rw [Measure.map_apply hm hs, lawMn_apply, lawMn_apply, massMn_dual]
  congr 1
  rw [← (mirrorClassEquiv n ℓ r).tsum_eq]
  refine tsum_congr fun m => ?_
  change (weight W.dual.ω (mirrorClass m) : ℝ≥0∞) * s.indicator 1 (mirrorClass m) = _
  rw [weight_mirrorClass]
  congr 1

/-! ### `M_{ℓ,r}` -/

/-- `M_{ℓ,r} ≃ M_{r,ℓ}` by mirroring. -/
def mirrorMLR (ℓ r : ℕ) : MLR ℓ r ≃ MLR r ℓ :=
  Equiv.sigmaCongrRight fun n => mirrorClassEquiv n ℓ r

theorem massMLR_dual (W : Weights) (ℓ r : ℕ) : W.dual.massMLR r ℓ = W.massMLR ℓ r := by
  unfold Weights.massMLR
  rw [← (mirrorMLR ℓ r).tsum_eq]
  refine tsum_congr fun m => ?_
  change W.dual.c ^ m.1 * (weight W.dual.ω (mirrorClass m.2) : ℝ≥0∞) = _
  rw [weight_mirrorClass, c_dual]

theorem lawMLR_apply (W : Weights) (ℓ r : ℕ) (s : Set (MLR ℓ r)) :
    W.lawMLR ℓ r s = (W.massMLR ℓ r)⁻¹ *
      ∑' m : MLR ℓ r, (W.c ^ m.1 * (weight W.ω m.2 : ℝ≥0∞)) * s.indicator 1 m := by
  have hs : MeasurableSet s := MeasurableSpace.measurableSet_top
  unfold Weights.lawMLR
  rw [Measure.smul_apply, Measure.sum_apply _ hs, smul_eq_mul]
  congr 1
  refine tsum_congr fun m => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

theorem lawMLR_dual (W : Weights) (ℓ r : ℕ) :
    W.dual.lawMLR r ℓ = (W.lawMLR ℓ r).map (mirrorMLR ℓ r) := by
  ext s hs
  have hm : Measurable (mirrorMLR ℓ r) := fun _ _ => MeasurableSpace.measurableSet_top
  rw [Measure.map_apply hm hs, lawMLR_apply, lawMLR_apply, massMLR_dual]
  congr 1
  rw [← (mirrorMLR ℓ r).tsum_eq]
  refine tsum_congr fun m => ?_
  change (W.dual.c ^ m.1 * (weight W.dual.ω (mirrorClass m.2) : ℝ≥0∞)) * s.indicator 1 (mirrorMLR ℓ r m) = _
  rw [weight_mirrorClass, c_dual]
  rfl

/-! ### Cone probabilities -/

theorem lawZ_coneEvent_dual (W : Weights) {n ℓ r : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    W.lawZ (coneEvent n ℓ r) = W.dual.lawZ (coneEvent n r ℓ) := by
  rw [Cor26.lawZ_coneEvent_eq W hn hℓ hr, Cor26.lawZ_coneEvent_eq W.dual hn hr hℓ, c_dual,
    massMn_dual]

/-- The bounds of `prop_2_11_exists` transfer from `(W, ℓ, r)` to `(W.dual, r, ℓ)` with the same
constants. -/
theorem coneEvent_lower_bound_dual (W : Weights) {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) {n : ℕ → ℕ}
    (hn : ∀ k, 1 ≤ n k) {c₁ c₂ α : ℝ}
    (h : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤ W.lawZ (coneEvent (n k) ℓ r)) :
    ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤ W.dual.lawZ (coneEvent (n k) r ℓ) := by
  intro k
  rw [← lawZ_coneEvent_dual W (hn k) hℓ hr]
  exact h k

/-- `prop_2_11_exists` for `W`, with the sequence also admissible for `(W.dual, r, ℓ)`. -/
theorem prop_2_11_exists_pair (W : Weights) :
    ∃ ℓ r : ℕ, 1 ≤ ℓ ∧ 1 ≤ r ∧ ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 1 ≤ n k) ∧
      ∃ c₁ c₂ α : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤ W.lawZ (coneEvent (n k) ℓ r)) ∧
        ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
          W.dual.lawZ (coneEvent (n k) r ℓ) := by
  obtain ⟨ℓ, r, hℓ, hr, n, hmono, hn, c₁, c₂, α, h1, h2, hα, hb⟩ := prop_2_11_exists W
  exact ⟨ℓ, r, hℓ, hr, n, hmono, hn, c₁, c₂, α, h1, h2, hα, hb,
    coneEvent_lower_bound_dual W hℓ hr hn hb⟩

end Mirror

end BipolarBusemann

end

end
