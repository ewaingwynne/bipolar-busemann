/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep

/-!
# `weightRep`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The weight `∏_{a,b ≥ 1} ω_{a,b}^{f_{a,b}(M)}` of a representative, with `0^0 = 1`
(S1-P2; `paper.txt:L190-206`, `paper.txt:L219`).  The product is a `finprod` over `ℕ+ × ℕ+`; only
finitely many exponents are nonzero, so it is the literal infinite product. -/
def weightRep (ω : ℕ+ → ℕ+ → ℝ≥0) {n ℓ r : ℕ} (M : Rep n ℓ r) : ℝ≥0 :=
  ∏ᶠ p : ℕ+ × ℕ+, ω p.1 p.2 ^ faceCount M.1 M.2.1.noMissing p.1 p.2

end BipolarBusemann

end

end
