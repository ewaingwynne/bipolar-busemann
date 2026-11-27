/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `leftLen`: The number of edges on the left boundary of the external face
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The number of edges on the left boundary of the external face: the present forward (tail) darts
on the external face, i.e. the edges oriented with the external face on their left
(Definition 2.2, S1 convention 2; `paper.txt:L573-587`). -/
def leftLen {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : ℕ :=
  Nat.card {e : Fin N // M.IsOuter e ∧ ¬ M.missing e ∧ M.tail e}

end BipolarBusemann

end

end
