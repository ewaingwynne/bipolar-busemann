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
# `Admissible`: The sequence `w` of Definition 1.5
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The sequence `w` of Definition 1.5 (1): distinct vertices `w_j`, `j ≥ 1`, such that for each `k ∈ K` the vertex
`u_k` can be joined to `w_j` by a directed path for all sufficiently large `j`.  Source: `paper.txt:L356-360`. -/
def Admissible {V : Type*} [Quiver V] (K : Set ℤ) (u : ℤ → V) (w : ℕ+ → V) : Prop :=
  Function.Injective w ∧ ∀ k ∈ K, ∀ᶠ j in Filter.atTop, Nonempty (Quiver.Path (u k) (w j))

end BipolarBusemann

end

end
