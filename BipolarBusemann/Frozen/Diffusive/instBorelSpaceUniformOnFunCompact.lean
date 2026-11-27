/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Diffusive.instMeasurableSpaceUniformOnFunCompact

/-!
# `instBorelSpaceUniformOnFunCompact`: The space of paths with the topology of uniform convergence on compacts is a Borel space ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The space of paths with the topology of uniform convergence on compacts is a Borel space for this σ-algebra.
Source: `paper.txt:L1805-1811`. -/
instance instBorelSpaceUniformOnFunCompact :
    BorelSpace (UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}) := ⟨rfl⟩

end BipolarBusemann

end

end
