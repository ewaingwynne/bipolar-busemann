module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab5
public import BipolarBusemann.Internal.Quadrant.BeadAssemble
public import BipolarBusemann.Internal.Quadrant.Forward
public import BipolarBusemann.Frozen.Local.ballOfHalf
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw

/-!
# Prop 4.1 (packet B5a): `ballOfHalf` is almost surely defined under a quadrant law

`ae_ballOfHalf_isSome`: if `μ` is a quadrant law started at `0`, then `μ`-almost surely `ballOfHalf ζ` is
`some _`.  This is `ballOfSub_spec` (local finiteness of the quadrant map from its cut vertices) applied
to `D = univ`, `e0 = 0`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory

theorem ballOfHalf_exists_of_beadGood {ζ : ℕ → Step} (hg : BeadGood ζ) :
    ∃ x : LocalMap, ballOfHalf ζ = some x := by
  have h0 : edgeEnd ζ (lamId ζ 0) false = some 0 := by
    have hl : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
    rw [hl]
    have he : (0 : ℕ) < (stageN ζ 0).E.length := by
      simp [stageN, KState.init]
    rw [edgeEnd_tail_eq ζ he]
    have := endId_zero_false ζ
    simp [endId, stageN, KState.init, KState.active, KState.edge]
  obtain ⟨x, hx, -⟩ := ballOfSub_spec hg Set.univ (e0 := lamId ζ 0) (Set.mem_univ _) h0
  exact ⟨x, hx⟩

/-- Under a quadrant law started at `0`, `ballOfHalf` is almost surely defined. -/
theorem ae_ballOfHalf_isSome (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∃ x : LocalMap, ballOfHalf ζ = some x := by
  filter_upwards [ae_beadGood W hμ] with ζ hg using ballOfHalf_exists_of_beadGood hg

end BipolarBusemann.Internal.Section4

end
