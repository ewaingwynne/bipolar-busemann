/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Busemann.Admissible
public import BipolarBusemann.Frozen.Busemann.IsBusemann

/-!
# `BusemannExists`: The Busemann function of the quiver along `{u_k}_{k ∈ K}` exists
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The Busemann function of the quiver along `{u_k}_{k ∈ K}` exists (Definition 1.5, `paper.txt:L356-371`,
without the "almost surely"): an admissible sequence `w` exists and there is exactly one function `U : K → ℤ`
with the Busemann property (the paper's `U : K → ℤ`, AUTO-5). -/
def BusemannExists {V : Type*} [Quiver V] (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) : Prop :=
  (∃ w, Admissible K u w) ∧ ∃! U : K → ℤ, IsBusemann X K h0 u U

end BipolarBusemann

end

end
