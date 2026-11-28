/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.HalfPlane
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Frozen.Quadrant.IsQMostGeodesic
public import BipolarBusemann.Internal.Quadrant.InfGeodLocalLeftMain

/-!
# Provider for `BipolarBusemann.lemma_3_6`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_3_6.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The proof is `BipolarBusemann.Internal.Quadrant.lemma_3_6_HP` (packets G4, G4b, G4c): after the R6
re-freeze the frozen `IsInfGeodesic` (distance in the quiver `HalfPlane ζ`) and `IsQMostGeodesic` are
definitionally the internal `IsInfGeodesicHP` and `IsQMostGeodesicHP`.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.lemma_3_6` (Lemma 3.6). -/
theorem lemma_3_6 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind)
    (left : Bool) :
    ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p : ℕ → ℕ, IsQMostGeodesic left xdp ζ x p :=
  Quadrant.lemma_3_6_HP W μ hμ xdp left

end BipolarBusemann.Internal

end
