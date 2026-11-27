/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.SideDarts
public import BipolarBusemann.Frozen.Geodesic.IsRestriction
public import BipolarBusemann.Frozen.Geodesic.IsLeftmostGeodesic

/-!
# `IsLeftPart`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `x ∈ MAll` is (the class of) `M^L` for the leftmost XDP geodesic `P` of the representative `M`
(Lemma 2.19, `paper.txt:L1274-1279`): the restriction `M'` of `M` to the closed left side of `P`, whose
external face is the face containing the reversed darts of `P` (the face to the right of `P` becomes
external), is isomorphic to a representative of `x`. -/
def IsLeftPart (X : XDPKind) {n ℓ r : ℕ} (M : Rep n ℓ r) (x : MAll) : Prop :=
  ∃ P, IsLeftmostGeodesic M.1 X P ∧
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin (2 * n)),
      IsRestriction M.1 M' ι ∧ Set.range ι = SideDarts M.1 P true ∧
      (∀ d ∈ P, ∃ d', ι d' = M.1.edgeInv d ∧ M'.IsOuter d') ∧
      ∃ M'' : Rep x.1 x.2.1 x.2.2.1, x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M'' ∧ Nonempty (DIso M''.1 M')

end BipolarBusemann

end

end
