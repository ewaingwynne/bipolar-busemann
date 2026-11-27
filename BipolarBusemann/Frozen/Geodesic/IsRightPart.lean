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
# `IsRightPart`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `x ∈ MAll` is (the class of) `M^R` for the leftmost XDP geodesic `P` of the representative `M`
(Lemma 2.19): the restriction of `M` to the closed right side of `P`, whose external face is the face
containing the darts of `P` themselves (the face to the left of `P` becomes external).  Source: `paper.txt:L1274-1279`. -/
def IsRightPart (X : XDPKind) {n ℓ r : ℕ} (M : Rep n ℓ r) (x : MAll) : Prop :=
  ∃ P, IsLeftmostGeodesic M.1 X P ∧
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin (2 * n)),
      IsRestriction M.1 M' ι ∧ Set.range ι = SideDarts M.1 P false ∧
      (∀ d ∈ P, ∃ d', ι d' = d ∧ M'.IsOuter d') ∧
      ∃ M'' : Rep x.1 x.2.1 x.2.2.1, x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M'' ∧ Nonempty (DIso M''.1 M')

end BipolarBusemann

end

end
