module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasClass
public import BipolarBusemann.Internal.Section4.HatMeasTau

/-!
# GEOm, part 3: the future functional `G₂`

`hatMapL` is measurable (the root `leftOutHalf ζ (endId ζ 0 false)` is an optional measurable root, as for
`hatMap'`).  `futFun` is `ζ ↦ (hatMapL (shiftN τ₁ ζ)).map mirror`, measurable on `ℕ → Step`; precomposed
with the reading of the coordinates `≥ 1` it gives `G₂ : (Set.Ici 1 → Step) → Option LocalMap`, and
`ae_geo_future` says that almost surely `hatMap (shiftSeq ξ τ₁) = G₂ ((Ψ ξ)|[1,∞))`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Internal.Section4 Infrastructure.Walk

/-- **`hatMapL` is measurable.** -/
theorem measurable_hatMapL : Measurable hatMapL := by
  have hρ : QbMeasOpt fun ζ => leftOutHalf ζ (endId ζ 0 false) := by
    have : (fun ζ => leftOutHalf ζ (endId ζ 0 false)) =
        fun ζ => leftOutHalf ζ (endId (fun _ => Step.east) 0 false) := by
      funext ζ; rw [hm_endId_zero ζ false]
    rw [this]; exact qbMeasOpt_leftOutHalf _
  exact measurable_bind_ballOfSub (D := fun ζ => {e | IsActiveEdge ζ e ∧
      e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false}) (Xm := fun _ => ∅)
    (ρ := fun ζ => leftOutHalf ζ (endId ζ 0 false))
    (fun e => (hm_measurableSet_isActive e).inter (hm_measurableSet_sideEdges false e))
    (fun e => MeasurableSet.empty) hρ

/-- The one-sided future functional: `hatMapL` at `τ₁`, mirrored. -/
def futFun (ζ : ℕ → Step) : Option LocalMap :=
  (hatMapL (shiftN (tauStop 1 ζ).toNat ζ)).map LocalMap.mirror

/-- Mirroring an optional local map is measurable for the `none`-isolated σ-algebra. -/
theorem measurable_optionMapMirror : Measurable (Option.map LocalMap.mirror) := by
  intro S hS
  change MeasurableSet (some ⁻¹' (Option.map LocalMap.mirror ⁻¹' S))
  have : some ⁻¹' (Option.map LocalMap.mirror ⁻¹' S) = LocalMap.mirror ⁻¹' (some ⁻¹' S) := by
    ext x; simp
  rw [this]
  exact LocalMap.measurable_mirror hS

theorem measurable_futFun : Measurable futFun :=
  measurable_optionMapMirror.comp
    (measurable_hatMapL.comp (measurable_shiftTau (isCoordStoppingTime_tauStop 1)))

/-- The coordinates `≥ 1` as a one-sided sequence. -/
def futSeq (ω : Set.Ici (1 : ℤ) → Step) : ℕ → Step := fun i => ω ⟨(i : ℤ) + 1, by simp only [Set.mem_Ici]; omega⟩

theorem measurable_futSeq : Measurable futSeq :=
  measurable_pi_iff.2 fun i => measurable_pi_apply _

/-- The future functional `G₂`. -/
def G2 (ω : Set.Ici (1 : ℤ) → Step) : Option LocalMap := futFun (futSeq ω)

theorem measurable_G2 : Measurable G2 := measurable_futFun.comp measurable_futSeq

theorem futSeq_restrict (η : ℤ → Step) : futSeq (fun j : Set.Ici (1 : ℤ) => η j) = shiftSeq η 0 := by
  funext i
  simp [futSeq, shiftSeq]

theorem ae_hatMapL_tau1Z (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    (hatMapL (shiftSeq ξ (tau1Z ξ))).map LocalMap.mirror = G2 (fun j : Set.Ici (1 : ℤ) => ξ j) := by
  filter_upwards [ae_shiftSeq_tauZ W 1] with ξ h
  have h' : shiftSeq ξ (tau1Z ξ) = shiftN (tauStop 1 (shiftSeq ξ 0)).toNat (shiftSeq ξ 0) := h
  rw [G2, futSeq_restrict]
  simp only [futFun, h']

/-- **The future half of GEO-5.** -/
theorem ae_geo_future (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    hatMap (shiftSeq ξ (tau1Z ξ)) =
      G2 (fun j : Set.Ici (1 : ℤ) => Transport.Psi ξ j) := by
  have h2 : ∀ᵐ ξ ∂W.lawZ, (hatMapL (shiftSeq (Transport.Psi ξ) (tau1Z (Transport.Psi ξ)))).map LocalMap.mirror =
      G2 (fun j : Set.Ici (1 : ℤ) => Transport.Psi ξ j) :=
    MeasureTheory.ae_of_ae_map (Transport.aemeasurable_Psi W)
      (by rw [Transport.coup_law]; exact ae_hatMapL_tau1Z W.dual)
  filter_upwards [geo_class W, h2] with ξ h1 h2
  rw [h1, h2]

end BipolarBusemann

end
