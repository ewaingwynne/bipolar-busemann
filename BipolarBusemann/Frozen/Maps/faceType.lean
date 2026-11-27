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
# `faceType`: The face type of the face through the dart `d`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The face type of the face through the dart `d`: the pair (number of backward darts, number of
forward darts) on its `faceSucc`-cycle, i.e. `(a, b)` = (length of the left boundary path, length of
the right boundary path) (S1 convention 2; `paper.txt:L176-181`).  CORRECT ONLY on maps without
missing edges (both darts of a missing edge are non-tail), which is the hypothesis `_hM` (the argument is
the fence and is not used in the body); it is used only through `faceCount` on bipolar maps.  Faces of stage
maps of the KMSW procedure use `KState.faceTypes`. -/
def faceType {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (_hM : ∀ d, ¬ M.missing d) (d : Fin N) : ℕ × ℕ :=
  (Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ ¬ M.tail e},
   Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ M.tail e})

end BipolarBusemann

end

end
