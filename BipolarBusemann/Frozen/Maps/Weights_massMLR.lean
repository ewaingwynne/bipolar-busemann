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
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MLR
public import BipolarBusemann.Frozen.Maps.weight

/-!
# `Weights.massMLR`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The normalizing constant `C_{ℓ,r} = ∑_{m ∈ M_{ℓ,r}} c^{s(m)} ∏_{a,b} ω_{a,b}^{f_{a,b}(m)}` of
(2.14) (`paper.txt:L1192-1197`), as an element of `ℝ≥0∞`; `s(m) = n` is the size of the class in
`M_{n,ℓ,r}`.  The paper shows `C_{ℓ,r} < ∞` (Lemma 2.18) and assumes `C_{ℓ,r} > 0` (footnote 11,
`paper.txt:L1203-1205`; S2-P10, AUTO-12); neither is built in. -/
def Weights.massMLR (W : Weights) (ℓ r : ℕ) : ℝ≥0∞ :=
  ∑' m : MLR ℓ r, W.c ^ m.1 * (weight W.ω m.2 : ℝ≥0∞)

end BipolarBusemann

end

end
