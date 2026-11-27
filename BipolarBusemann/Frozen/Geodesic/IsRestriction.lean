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
# `IsRestriction`: `M'` is the restriction of `M` to the dart set
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `M'` is the restriction of `M` to the dart set `ι(Fin N')` (closed under `edgeInv`): `ι` commutes
with the edge involution, preserves the flags, and the rotation of `M'` is the first return of the
rotation of `M` to the dart set (the submap consisting of the corresponding vertices, edges and faces,
as in the definition of `M^L`, `M^R` in Lemma 2.19, `paper.txt:L1274-1279`). -/
def IsRestriction {N N' : ℕ} (M : DirectedMapWithMissing (Fin N)) (M' : DirectedMapWithMissing (Fin N'))
    (ι : Fin N' ↪ Fin N) : Prop :=
  (∀ d, ι (M'.edgeInv d) = M.edgeInv (ι d)) ∧
  (∀ d, ∃ k, 0 < k ∧ M.rot^[k] (ι d) = ι (M'.rot d) ∧
      ∀ j, 0 < j → j < k → M.rot^[j] (ι d) ∉ Set.range ι) ∧
  (∀ d, M'.missing d ↔ M.missing (ι d)) ∧ (∀ d, M'.tail d ↔ M.tail (ι d))

end BipolarBusemann

end

end
