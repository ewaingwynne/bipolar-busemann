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
public import BipolarBusemann.Frozen.Busemann.XDPKind_fin_opt
public import BipolarBusemann.Frozen.Busemann.Admissible

/-!
# `IsBusemann`: `U : K → ℤ` is a Busemann function of `{u_k}_{k ∈ K}` for `XDP` (Definition 1.5 
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `U : K → ℤ` is a Busemann function of `{u_k}_{k ∈ K}` for `XDP` (Definition 1.5 (2), (1.11)-(1.12),
`paper.txt:L356-371`; AUTO-5): `U(0) = 0` and, for every admissible sequence `w` and `k, k' ∈ K`,
`U(k') - U(k) = XDP(u_{k'}, w_j) - XDP(u_k, w_j)` for all large `j`, the two values being finite. -/
def IsBusemann {V : Type*} [Quiver V] (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) (U : K → ℤ) : Prop :=
  U ⟨0, h0⟩ = 0 ∧ ∀ w : ℕ+ → V, Admissible K u w → ∀ k k' : K, ∀ᶠ j in Filter.atTop,
    ∃ m n : ℕ, X.fin? (u k') (w j) = some m ∧ X.fin? (u k) (w j) = some n ∧ U k' - U k = (m : ℤ) - n

end BipolarBusemann

end

end
