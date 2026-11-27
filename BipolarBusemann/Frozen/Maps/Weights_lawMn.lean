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
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.Weights_massMn

/-!
# `Weights.lawMn`: The law of the random `Ω`-weighted bipolar-oriented planar map `M_n` of size `n` with ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The law of the random `Ω`-weighted bipolar-oriented planar map `M_n` of size `n` with left
boundary length `ℓ` and right boundary length `r` (Definition 1.3, (1.2); `paper.txt:L183-203`): the
class `m` has mass `C_{n,ℓ,r}⁻¹ ∏_{a,b} ω_{a,b}^{f_{a,b}(m)}`.  It is defined for every `Ω`, as a
normalized sum of Dirac masses, with the normalization in `ℝ≥0∞`: it is a probability measure exactly
when `0 < C_{n,ℓ,r}` (the paper's premise, footnote 4) and is the zero measure when `C_{n,ℓ,r} = 0`
(`0⁻¹ = ⊤` acts on the zero measure).  No fallback distribution is chosen; statements about it
carry the hypothesis `0 < W.massMn n ℓ r`. -/
def Weights.lawMn (W : Weights) (n ℓ r : ℕ) : Measure (Mnlr n ℓ r) :=
  (W.massMn n ℓ r)⁻¹ • Measure.sum fun m => (weight W.ω m : ℝ≥0∞) • Measure.dirac m

end BipolarBusemann

end

end
