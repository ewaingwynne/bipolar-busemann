module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ZhatLawMain
public import BipolarBusemann.Internal.Section4.Lemma413BR2
public import BipolarBusemann.Internal.Section4.Prop41LawHalf
public import BipolarBusemann.Internal.LocalLimit.MeasBall
public import BipolarBusemann.Internal.LocalLimit.Reflect
public import BipolarBusemann.Internal.Quadrant.Law
public import BipolarBusemann.Frozen.Anchors.exists_unique_quadrantLaw

/-!
# Prop 4.1 (packet B5a): the walk-level a.s. identification `hatMap = ballOfHalf ∘ Ẑ` and its transfer

Everything is stated at the level of the one-sided walk `ζ ~ W.lawN`; the two-sided statements follow
since `ξ ↦ shiftSeq ξ n` is measure preserving `W.lawZ → W.lawN` for every `n : ℤ`.

* `measurePreserving_shiftSeq`: `ξ ↦ shiftSeq ξ n` maps `W.lawZ` to `W.lawN`.
* `ae_lawN_hatMap_eq`: `W.lawN`-a.s. `hatMap ζ = ballOfHalf (ZlZhatT ζ)` (BR2).
* `map_ZhatT_eq`: `W.lawN.map ZlZhatT` is any quadrant law (BR1 + uniqueness).
* `prop41_c`, `prop41_d`: conjuncts (c) and (d) of `prop_4_1`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory
open scoped ENNReal NNReal

theorem measurePreserving_shiftSeq (W : Weights) (n : ℤ) :
    MeasurePreserving (fun ξ : ℤ → Step => shiftSeq ξ n) W.lawZ W.lawN := by
  have h := BipolarBusemann.Internal.LocalLimit.Exhaust.measurePreserving_compInj W
    (fun i : ℕ => n + (i : ℤ) + 1) (fun a b hab => by simpa using hab)
  exact h

/-- BR2 on the walk: `hatMap ζ = ballOfHalf (ZlZhatT ζ)` almost surely. -/
theorem ae_lawN_hatMap_eq (W : Weights) :
    ∀ᵐ ζ ∂W.lawN, hatMap ζ = ballOfHalf (ZlZhatT ζ) := by
  filter_upwards [zl_ae_goodSeq W] with ζ hG
  have h := lemma413_BR2 hG.1 hG.2
  simp only [ZlZhatT, if_pos hG]
  exact h

/-- The law of `Ẑ` under `W.lawN` is every quadrant law started at `0`. -/
theorem map_ZhatT_eq (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    W.lawN.map ZlZhatT = μ := by
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_of_quadrantLaw W hμ
  have hmeas : Measurable ZlZhatT := zl_measurable_ZhatT W
  have h1 : W.lawN.map ZlZhatT = W.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0)) := by
    rw [← zl_map_shift0 W, Measure.map_map hmeas zl_measurable_shift0]
    refine Measure.map_congr ?_
    filter_upwards [BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ hO
    have hG : ZlGoodSeq (shiftSeq ξ 0) := ⟨hL_of_oscZ hO, hR_of_oscZ hO⟩
    simp [ZlZhatT, hG]
  haveI : IsProbabilityMeasure (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)) :=
    (Measure.isProbabilityMeasure_map_iff (zl_aemeasurable_Zhat_shift W)).2 inferInstance
  obtain ⟨ν, _, hν⟩ := exists_unique_quadrantLaw W 0
  rw [h1, hν _ ⟨inferInstance, zl_br1_isQuadrantLaw W⟩, hν μ ⟨inferInstance, hμ⟩]

theorem measurableSet_ballEq (r : ℕ) (c : BallClass) :
    MeasurableSet {ζ : ℕ → Step | ∃ x : LocalMap, ballOfHalf ζ = some x ∧ x.ball r = c} := by
  have hB : MeasurableSet {o : Option LocalMap | ∃ x : LocalMap, o = some x ∧ x.ball r = c} := by
    show MeasurableSet (some ⁻¹' {o : Option LocalMap | ∃ x : LocalMap, o = some x ∧ x.ball r = c})
    have : (some ⁻¹' {o : Option LocalMap | ∃ x : LocalMap, o = some x ∧ x.ball r = c}) =
        {x : LocalMap | x.ball r = c} := by
      ext x; simp
    rw [this]
    exact BipolarBusemann.Internal.LocalLimit.Reflect.measurableSet_cylinder r c
  exact BipolarBusemann.Meas.measurable_ballOfHalf hB

/-- Almost surely `ballOfHalf (Ẑ ζ)` is defined, for `ζ ~ W.lawN`. -/
theorem ae_lawN_ballOfHalf_ZhatT (W : Weights) :
    ∀ᵐ ζ ∂W.lawN, ∃ x : LocalMap, ballOfHalf (ZlZhatT ζ) = some x := by
  obtain ⟨μ, ⟨-, hμ⟩, -⟩ := exists_unique_quadrantLaw W 0
  have h := ae_ballOfHalf_isSome W hμ
  rw [← map_ZhatT_eq W hμ] at h
  exact ae_of_ae_map (zl_measurable_ZhatT W).aemeasurable h

/-- **Conjunct (c), walk level.** -/
theorem ae_lawN_hatMap_isSome (W : Weights) : ∀ᵐ ζ ∂W.lawN, ∃ x : LocalMap, hatMap ζ = some x := by
  filter_upwards [ae_lawN_hatMap_eq W, ae_lawN_ballOfHalf_ZhatT W] with ζ h1 h2
  rwa [h1]

/-- **Prop 4.1 (c)**, for every `n : ℤ`. -/
theorem prop41_c (W : Weights) (n : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x :=
  (measurePreserving_shiftSeq W n).quasiMeasurePreserving.ae (ae_lawN_hatMap_isSome W)

/-- **Prop 4.1 (d)**, for every `n : ℤ`. -/
theorem prop41_d (W : Weights) (n : ℤ) :
    ∀ μ : Measure (ℕ → Step), IsQuadrantLaw W 0 μ → ∀ (r : ℕ) (c : BallClass),
      W.lawZ {ξ : ℤ → Step | ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x ∧ x.ball r = c} =
        μ {ζ : ℕ → Step | ∃ x : LocalMap, ballOfHalf ζ = some x ∧ x.ball r = c} := by
  intro μ hμ r c
  have hmp := measurePreserving_shiftSeq W n
  set B := {ζ : ℕ → Step | ∃ x : LocalMap, ballOfHalf ζ = some x ∧ x.ball r = c} with hB
  have hBm : MeasurableSet B := measurableSet_ballEq r c
  have hA : (fun ξ : ℤ → Step => shiftSeq ξ n) ⁻¹' {ζ | ∃ x : LocalMap, hatMap ζ = some x ∧ x.ball r = c}
      =ᵐ[W.lawZ] (fun ξ : ℤ → Step => shiftSeq ξ n) ⁻¹' (ZlZhatT ⁻¹' B) := by
    have := hmp.quasiMeasurePreserving.ae (ae_lawN_hatMap_eq W)
    filter_upwards [this] with ξ hξ
    simp only [eq_iff_iff, Set.mem_preimage, Set.mem_ofPred_eq, hB, hξ]
  have e1 := measure_congr hA
  have hZ : MeasurableSet (ZlZhatT ⁻¹' B) := zl_measurable_ZhatT W hBm
  change W.lawZ ((fun ξ : ℤ → Step => shiftSeq ξ n) ⁻¹' {ζ | ∃ x : LocalMap, hatMap ζ = some x ∧ x.ball r = c}) = _
  rw [e1, hmp.measure_preimage hZ.nullMeasurableSet, ← Measure.map_apply (zl_measurable_ZhatT W) hBm,
    map_ZhatT_eq W hμ]

/-- Shift transfer: a `W.lawN`-a.s. property of the one-sided walk holds for `shiftSeq ξ n`, a.s. in `ξ`,
for each `n : ℤ`. -/
theorem ae_shiftSeq_of_lawN (W : Weights) {P : (ℕ → Step) → Prop} (h : ∀ᵐ ζ ∂W.lawN, P ζ) (n : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, P (shiftSeq ξ n) :=
  (measurePreserving_shiftSeq W n).quasiMeasurePreserving.ae h

/-- General shift lemma: a `W.lawN`-a.s. property holds simultaneously for all `shiftSeq ξ n`, a.s. in `ξ`. -/
theorem ae_all_shift (W : Weights) {P : (ℕ → Step) → Prop} (h : ∀ᵐ ζ ∂W.lawN, P ζ) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, P (shiftSeq ξ n) :=
  ae_all_iff.2 fun n => ae_shiftSeq_of_lawN W h n

/-- BR2 on the walk, with `Zhat`. -/
theorem ae_lawN_hatMap_eq_Zhat (W : Weights) :
    ∀ᵐ ζ ∂W.lawN, hatMap ζ = ballOfHalf (Zhat ζ) := by
  filter_upwards [zl_ae_goodSeq W] with ζ hG using lemma413_BR2 hG.1 hG.2

/-- **BR2 for all `n`.** -/
theorem lemma413_BR2_ae_all (W : Weights) (n : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, hatMap (shiftSeq ξ n) = ballOfHalf (Zhat (shiftSeq ξ n)) :=
  ae_shiftSeq_of_lawN W (ae_lawN_hatMap_eq_Zhat W) n

end BipolarBusemann.Internal.Section4

end
