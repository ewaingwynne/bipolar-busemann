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
# `KState.edge`: The edge record of the edge `e`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edge record of the edge `e`.  The value `⟨0, 0, false⟩` for `e ≥ |E|` is a total-function
convention that is never reached on well-formed states (`KState.wf`).  Source: `paper.txt:L604-679`. -/
def KState.edge (s : KState) (e : ℕ) : ERec := s.E.getD e ⟨0, 0, false⟩

end BipolarBusemann

end

end
