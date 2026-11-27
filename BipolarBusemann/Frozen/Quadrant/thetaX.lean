/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Quadrant.qGeod
public import BipolarBusemann.Frozen.Quadrant.coalescence_opt

/-!
# `thetaX`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The pair `(θ_k^-, θ_k)` of (4.4) for the q-most XDP geodesics from `x_{k-1}` and `x_k` (`paper.txt:L2458-2466`). -/
def thetaX (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℤ) : Option (ℕ × ℕ) :=
  (qGeod left X ζ (k - 1)).bind fun p => (qGeod left X ζ k).bind fun q => coalescence? p q

end BipolarBusemann

end

end
