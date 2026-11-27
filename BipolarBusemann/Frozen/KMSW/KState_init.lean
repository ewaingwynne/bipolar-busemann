/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.ERec
public import BipolarBusemann.Frozen.KMSW.KState

/-!
# `KState.init`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The stage `(m_0, λ_0)`: a single directed active edge `λ_0` (west to east) with
`∂^L m_0 = ∂^R m_0 = {λ_0}` (`paper.txt:L609-611`). -/
def KState.init : KState where
  E := [⟨0, 1, false⟩]
  nv := 2
  UL := [0]
  UR := []
  LR := [0]
  LL := []
  faces := []

end BipolarBusemann

end

end
