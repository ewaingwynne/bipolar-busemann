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
# `conditionedLimitPath`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The path `t ↦ (A_t, ρ A_t + √(1 - ρ²) B_t)` of Lemma 3.11 (`paper.txt:L1805-1811`): `A` is the 3d Bessel process
`√(W¹² + W²² + W³²)` built from three of the four Brownian motions `B 0, B 1, B 2` and `B 3` is the independent
standard one-dimensional Brownian motion. -/
def conditionedLimitPath {Ω' : Type*} (ρ : ℝ) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (ω : Ω') (t : ℝ≥0) : ℝ × ℝ :=
  (Real.sqrt (B 0 t ω ^ 2 + B 1 t ω ^ 2 + B 2 t ω ^ 2),
    ρ * Real.sqrt (B 0 t ω ^ 2 + B 1 t ω ^ 2 + B 2 t ω ^ 2) + Real.sqrt (1 - ρ ^ 2) * B 3 t ω)

end BipolarBusemann

end

end
