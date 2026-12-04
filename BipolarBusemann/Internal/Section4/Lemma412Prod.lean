module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Internal.Section4.ZhatLawMain

/-!
# `lemma_4_12` (packet T6bF-pre), part 4: future and past of the two-sided walk

The two-sided walk is a product of its future `ζ = shiftSeq ξ 0` and its past `ω i = ξ (-i)`:
`map_lawZ_future_past : lawZ.map (future, past) = lawN.prod lawN`.  Consequently an almost sure property of
`shiftSeq ξ 0` (not necessarily measurable) is an almost sure property of the one-sided walk
(`ae_lawN_of_ae_lawZ_shift0`), the converse of `ae_shiftSeq_of_lawN`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- The past `i ↦ ξ (-i)` of a two-sided walk. -/
def pastSeq (ξ : ℤ → Step) : ℕ → Step := fun i => ξ (-(i : ℤ))

/-- The two-sided walk with future `ζ` and past `ω`. -/
def joinSeq (ζ ω : ℕ → Step) : ℤ → Step := fun z => if 0 < z then ζ (z - 1).toNat else ω (-z).toNat

theorem measurable_joinSeq : Measurable (fun p : (ℕ → Step) × (ℕ → Step) => joinSeq p.1 p.2) := by
  refine Measurable.of_eval fun z => ?_
  by_cases hz : 0 < z
  · simp only [joinSeq, hz, if_true]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [joinSeq, hz, if_false]
    exact (measurable_pi_apply _).comp measurable_snd

theorem joinSeq_future (ζ ω : ℕ → Step) : shiftSeq (joinSeq ζ ω) 0 = ζ := by
  funext i
  simp only [shiftSeq, joinSeq]
  have : (0 : ℤ) < 0 + (i : ℤ) + 1 := by omega
  rw [if_pos this]
  congr 1
  omega

theorem joinSeq_future_past (ξ : ℤ → Step) : joinSeq (shiftSeq ξ 0) (pastSeq ξ) = ξ := by
  funext z
  simp only [joinSeq, shiftSeq, pastSeq]
  by_cases hz : 0 < z
  · rw [if_pos hz]; congr 1; omega
  · rw [if_neg hz]; congr 1; omega

theorem map_lawZ_future_past (W : Weights) :
    W.lawZ.map (fun ξ => (shiftSeq ξ 0, pastSeq ξ)) = W.lawN.prod W.lawN := by
  have hnu : IsProbabilityMeasure W.nu := inferInstance
  have hN : IsProbabilityMeasure W.lawN := by unfold Weights.lawN; infer_instance
  -- index bijection `Bool × ℕ → ℤ`
  let idx : Bool × ℕ → ℤ := fun p => if p.1 then (p.2 : ℤ) + 1 else -(p.2 : ℤ)
  have hidx : Function.Injective idx := by
    rintro ⟨a, m⟩ ⟨b, n⟩ h
    cases a <;> cases b <;> simp [idx] at h ⊢ <;> omega
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => W.nu) hidx
  have h2 := Measure.infinitePi_map_curry (μ := fun (_ : Bool) (_ : ℕ) => W.nu)
  have h3 := Measure.infinitePi_map_eval_prod (P := fun _ : Bool => W.lawN) (i := true) (j := false)
    (by decide)
  have hF1 : Measurable (fun (ξ : ℤ → Step) (p : Bool × ℕ) => ξ (idx p)) :=
    Measurable.of_eval fun p => measurable_pi_apply (idx p)
  have hc : Measurable (MeasurableEquiv.curry Bool ℕ Step) := (MeasurableEquiv.curry Bool ℕ Step).measurable
  have hP : Measurable (fun ω : Bool → ℕ → Step => (ω true, ω false)) :=
    (measurable_pi_apply true).prodMk (measurable_pi_apply false)
  have e : (fun ξ : ℤ → Step => (shiftSeq ξ 0, pastSeq ξ)) =
      (fun ω : Bool → ℕ → Step => (ω true, ω false)) ∘ (MeasurableEquiv.curry Bool ℕ Step) ∘
        (fun (ξ : ℤ → Step) (p : Bool × ℕ) => ξ (idx p)) := by
    funext ξ
    simp only [Function.comp, MeasurableEquiv.curry, MeasurableEquiv.coe_mk, Equiv.curry_apply, Function.curry,
      Prod.mk.injEq, idx, shiftSeq, pastSeq]
    refine ⟨funext fun m => ?_, funext fun m => ?_⟩
    · show ξ (0 + (m : ℤ) + 1) = ξ ((m : ℤ) + 1)
      congr 1; omega
    · rfl
  rw [e, ← Measure.map_map hP (hc.comp hF1), ← Measure.map_map hc hF1]
  have h1' : W.lawZ.map (fun (ξ : ℤ → Step) (p : Bool × ℕ) => ξ (idx p)) =
      Measure.infinitePi (fun _ : Bool × ℕ => W.nu) := h1
  rw [h1', h2]
  exact h3

/-- **An almost sure property of the future `shiftSeq ξ 0` is an almost sure property of the one-sided walk**
(for properties that need not be measurable). -/
theorem ae_lawN_of_ae_lawZ_shift0 (W : Weights) {Q : (ℕ → Step) → Prop}
    (h : ∀ᵐ ξ ∂W.lawZ, Q (shiftSeq ξ 0)) : ∀ᵐ ζ ∂W.lawN, Q ζ := by
  have hN : IsProbabilityMeasure W.lawN := by unfold Weights.lawN; infer_instance
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hpair : Measurable (fun ξ : ℤ → Step => (shiftSeq ξ 0, pastSeq ξ)) :=
    (Measurable.of_eval fun i => measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply _)
  have hN'm : MeasurableSet ((fun p : (ℕ → Step) × (ℕ → Step) => joinSeq p.1 p.2) ⁻¹' N) :=
    measurable_joinSeq hNm
  have h0 : (W.lawN.prod W.lawN) ((fun p : (ℕ → Step) × (ℕ → Step) => joinSeq p.1 p.2) ⁻¹' N) = 0 := by
    rw [← map_lawZ_future_past, Measure.map_apply hpair hN'm]
    have : (fun ξ : ℤ → Step => (shiftSeq ξ 0, pastSeq ξ)) ⁻¹'
        ((fun p : (ℕ → Step) × (ℕ → Step) => joinSeq p.1 p.2) ⁻¹' N) = N := by
      ext ξ; simp only [Set.mem_preimage, joinSeq_future_past]
    rw [this]; exact hN0
  have h1 := (Measure.measure_prod_null hN'm).1 h0
  filter_upwards [h1] with ζ hζ
  by_contra hQ
  have hall : Prod.mk ζ ⁻¹' ((fun p : (ℕ → Step) × (ℕ → Step) => joinSeq p.1 p.2) ⁻¹' N) = Set.univ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact hsub (by simp only [Set.mem_setOf_eq, joinSeq_future]; exact hQ)
  have : W.lawN (Prod.mk ζ ⁻¹' ((fun p : (ℕ → Step) × (ℕ → Step) => joinSeq p.1 p.2) ⁻¹' N)) = 0 := hζ
  rw [hall, measure_univ] at this
  exact one_ne_zero this

end BipolarBusemann.Internal.Section4

end

end
