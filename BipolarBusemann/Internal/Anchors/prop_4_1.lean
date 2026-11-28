/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.LocalMap_ball
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap
public import BipolarBusemann.Frozen.Local.ballOfHalf
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Frozen.Quadrant.hatMap
public import BipolarBusemann.Frozen.Quadrant.hatMap_prime
public import BipolarBusemann.Internal.Section4.Indep41Law

/-!
# Provider for `BipolarBusemann.prop_4_1`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_4_1.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The proof is the conjunction of `Section4.prop41_indep` (independence, packet T6a: GEO-5 functional
form, the coupling law and strong Markov at `τ₁`), `Section4.prop41_b`, `Section4.prop41_c` and
`Section4.prop41_d` (packet B5a).
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.prop_4_1` (Proposition 4.1). -/
theorem prop_4_1 (W : Weights) (n : ℤ) :
    IndepFun (fun ξ : ℤ → Step => hatMap (shiftSeq ξ n)) (fun ξ : ℤ → Step => hatMap' (shiftSeq ξ n)) W.lawZ ∧
    (∀ᵐ ξ ∂W.lawZ, (hatMap' (shiftSeq ξ n)).isSome) ∧
    (∀ᵐ ξ ∂W.lawZ, ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x) ∧
    ∀ μ : Measure (ℕ → Step), IsQuadrantLaw W 0 μ → ∀ (r : ℕ) (c : BallClass),
      W.lawZ {ξ : ℤ → Step | ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x ∧ x.ball r = c} =
        μ {ζ : ℕ → Step | ∃ x : LocalMap, ballOfHalf ζ = some x ∧ x.ball r = c} :=
  ⟨Section4.prop41_indep W n, Section4.prop41_b W n, Section4.prop41_c W n, Section4.prop41_d W n⟩

end BipolarBusemann.Internal

end
