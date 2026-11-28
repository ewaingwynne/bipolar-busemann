module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RecoverMain
public import BipolarBusemann.Internal.Section4.Prop41LawMain

/-!
# Half-plane recovery (packet W1): the almost sure statements

* `ae_phiHalf_ballOfHalf`: for every quadrant law `μ` started at `0`, `μ`-a.s. `Φ̂ (ballOfHalf ζ) = ζ`;
* `ae_phiHalf_hatMap`: `W.lawZ`-a.s. `Φ̂ (hatMap (shiftSeq ξ 0)) = Ẑ (shiftSeq ξ 0)`, by BR2
  (`lemma413_BR2_ae_all`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- **RC for `ballOfHalf`.**  Under a quadrant law started at `0`, almost surely `ballOfHalf ζ` is defined and
`Φ̂ (ballOfHalf ζ) = ζ`. -/
theorem ae_phiHalf_ballOfHalf (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∃ x : LocalMap, ballOfHalf ζ = some x ∧ PhiHalf x = some ζ := by
  filter_upwards [ae_beadGood W hμ] with ζ hg
  obtain ⟨x, hx⟩ := ballOfHalf_exists_of_beadGood hg
  exact ⟨x, hx, phiHalf_ballOfHalf hg hx⟩

/-- The same statement with `Φ̂` on optional maps. -/
theorem ae_phiHalfOpt_ballOfHalf (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, PhiHalfOpt (ballOfHalf ζ) = some ζ := by
  filter_upwards [ae_phiHalf_ballOfHalf W hμ] with ζ ⟨x, hx, hφ⟩
  simp [PhiHalfOpt, hx, hφ]

/-- **RC for the quadrant map.**  Almost surely, `Φ̂ (M̂_{0,∞}) = Ẑ`. -/
theorem ae_phiHalf_hatMap (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, PhiHalfOpt (hatMap (shiftSeq ξ 0)) = some (Zhat (shiftSeq ξ 0)) := by
  have h1 := ae_phiHalfOpt_ballOfHalf W (zl_br1_isQuadrantLaw W)
  have h2 := ae_of_ae_map (zl_aemeasurable_Zhat_shift W) h1
  filter_upwards [lemma413_BR2_ae_all W 0, h2] with ξ hb hφ
  rw [hb]
  exact hφ

/-- The recovered map is measurable, and `Φ̂ (hatMap ·) = Ẑ` as functions into `ℕ → Step`
(almost surely, on the set where `hatMap` is defined). -/
theorem ae_phiHT_hatMap (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∃ x : LocalMap, hatMap (shiftSeq ξ 0) = some x ∧
      PhiHT x = Zhat (shiftSeq ξ 0) := by
  filter_upwards [ae_phiHalf_hatMap W, BipolarBusemann.Internal.Section4.prop41_c W 0] with ξ h ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  rw [PhiHalfOpt, hx] at h
  exact ((PhiHalf_eq_some_iff x _).1 h).2

end BipolarBusemann.Internal.Section4.Recover

end

end
