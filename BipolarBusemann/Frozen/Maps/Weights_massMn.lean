/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.weight

/-!
# `Weights.massMn`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The normalizing constant `C_{n,ℓ,r} = ∑_{m ∈ M_{n,ℓ,r}} ∏_{a,b} ω_{a,b}^{f_{a,b}(m)}` of (1.2), as an
element of `ℝ≥0∞` (`paper.txt:L197-203`).  The set is finite, so the value is finite; the paper's
standing premise `C_{n,ℓ,r} > 0` (footnote 4, `paper.txt:L219-220`) is NOT built in. -/
def Weights.massMn (W : Weights) (n ℓ r : ℕ) : ℝ≥0∞ := ∑' m : Mnlr n ℓ r, (weight W.ω m : ℝ≥0∞)

end BipolarBusemann

end

end
