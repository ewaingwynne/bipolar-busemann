/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.IsXDPGeodesic

/-!
# `geodLen?`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The length `|P| = XDP_M(x, y)` of the XDP geodesics from the source to the sink, as a function of the
class `c`: `some h` when `h` is the unique length of an XDP geodesic of a representative of `c`, and
`none` otherwise (never, for bipolar maps; Lemma 2.19, `paper.txt:L1276-1279`). -/
def geodLen? (X : XDPKind) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : Option ℕ := by
  classical
  exact if h : ∃! m : ℕ, ∃ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c ∧
      ∃ P, IsXDPGeodesic M.1 X P ∧ P.length = m
    then some h.choose else none

end BipolarBusemann

end

end
