module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Indep41Main

/-!
# Prop 4.1 (a) for every `n`, packet T6a

* `law_pair_tau1`: the pair `(hatMap, hatMap')` at `τ₁` has the law of the pair at `0`.
* `prop41_indep`: conjunct (a) of `prop_4_1` for all `n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory ProbabilityTheory

theorem measurable_hatPair : Measurable fun ζ : ℕ → Step => (hatMap ζ, hatMap' ζ) :=
  measurable_hatMap.prodMk measurable_hatMap'

theorem aemeasurable_shiftSeq_tau1Z (W : Weights) :
    AEMeasurable (fun ξ : ℤ → Step => shiftSeq ξ (tau1Z ξ)) W.lawZ := by
  have hm : Measurable fun ξ : ℤ → Step =>
      shiftN (tauStop 1 (shiftSeq ξ 0)).toNat (shiftSeq ξ 0) :=
    (measurable_shiftTau (isCoordStoppingTime_tauStop 1)).comp zl_measurable_shift0
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_shiftSeq_tauZ W 1] with ξ h
  exact h.symm

/-- The pair at `τ₁` has the law of the pair at `0`. -/
theorem law_pair_tau1 (W : Weights) :
    W.lawZ.map (fun ξ => (hatMap (shiftSeq ξ (tau1Z ξ)), hatMap' (shiftSeq ξ (tau1Z ξ)))) =
      W.lawZ.map (fun ξ => (hatMap (shiftSeq ξ 0), hatMap' (shiftSeq ξ 0))) := by
  have h1 : W.lawZ.map (fun ξ => shiftSeq ξ (tau1Z ξ)) = W.lawN := map_shiftSeq_tau W 1
  have h0 : W.lawZ.map (fun ξ => shiftSeq ξ 0) = W.lawN := zl_map_shift0 W
  have e1 : (fun ξ : ℤ → Step => (hatMap (shiftSeq ξ (tau1Z ξ)), hatMap' (shiftSeq ξ (tau1Z ξ)))) =
      (fun ζ : ℕ → Step => (hatMap ζ, hatMap' ζ)) ∘ (fun ξ => shiftSeq ξ (tau1Z ξ)) := rfl
  have e0 : (fun ξ : ℤ → Step => (hatMap (shiftSeq ξ 0), hatMap' (shiftSeq ξ 0))) =
      (fun ζ : ℕ → Step => (hatMap ζ, hatMap' ζ)) ∘ (fun ξ => shiftSeq ξ 0) := rfl
  rw [e1, e0, ← AEMeasurable.map_map_of_aemeasurable measurable_hatPair.aemeasurable
    (aemeasurable_shiftSeq_tau1Z W), ← Measure.map_map measurable_hatPair zl_measurable_shift0, h1, h0]

/-- **Prop 4.1 (a)**, for every `n : ℤ`. -/
theorem prop41_indep (W : Weights) (n : ℤ) :
    IndepFun (fun ξ : ℤ → Step => hatMap (shiftSeq ξ n))
      (fun ξ : ℤ → Step => hatMap' (shiftSeq ξ n)) W.lawZ := by
  have h0 : IndepFun (fun ξ : ℤ → Step => hatMap (shiftSeq ξ 0))
      (fun ξ : ℤ → Step => hatMap' (shiftSeq ξ 0)) W.lawZ :=
    indepFun_of_map_pair_eq (aemeasurable_hatMap_tau1Z W) (aemeasurable_hatMap'_tau1Z W)
      (aemeasurable_hatMap_shift _ 0) (aemeasurable_hatMap'_shift _ 0) (law_pair_tau1 W) (indep_tau1 W)
  refine indepFun_of_map_pair_eq (aemeasurable_hatMap_shift _ 0) (aemeasurable_hatMap'_shift _ 0)
    (aemeasurable_hatMap_shift _ n) (aemeasurable_hatMap'_shift _ n) ?_ h0
  have hn := (measurePreserving_shiftSeq W n).map_eq
  have h00 := (measurePreserving_shiftSeq W 0).map_eq
  have e : ∀ m : ℤ, (fun ξ : ℤ → Step => (hatMap (shiftSeq ξ m), hatMap' (shiftSeq ξ m))) =
      (fun ζ : ℕ → Step => (hatMap ζ, hatMap' ζ)) ∘ (fun ξ => shiftSeq ξ m) := fun m => rfl
  rw [e, e, ← Measure.map_map measurable_hatPair (measurePreserving_shiftSeq W n).measurable, hn,
    ← Measure.map_map measurable_hatPair (measurePreserving_shiftSeq W 0).measurable, h00]

end BipolarBusemann.Internal.Section4

end
