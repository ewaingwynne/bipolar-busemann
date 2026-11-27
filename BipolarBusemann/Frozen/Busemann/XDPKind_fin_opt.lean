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
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist

/-!
# `XDPKind.fin?`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The value `XDP(a, b)` of Definition 1.2 when it is a finite number: `some n` if `XDP(a, b) = n ∈ ℕ`, and `none` if
there is no directed path from `a` to `b` or (for LDP) the path lengths are unbounded.  The Busemann predicate
requires the values in (1.12) to be finite (AUTO-5, S1-P5).  Source: `paper.txt:L112-117`, `paper.txt:L361-371`. -/
def XDPKind.fin? {V : Type*} [Quiver V] (X : XDPKind) (a b : V) : Option ℕ := by
  classical
  exact if h : ∃ n : ℕ, X.dist a b = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) then some h.choose else none

end BipolarBusemann

end

end
