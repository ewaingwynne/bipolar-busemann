/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.ZwalkN

/-!
# `diffusiveWalk`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The re-scaled walk `t ↦ n^{-1/2} (L̂(⌊tn⌋)/σ_L, R̂(⌊tn⌋)/σ_R)` of Lemma 3.11 (`paper.txt:L1805-1811`), as a step
path `ℝ≥0 → ℝ × ℝ`, for the walk with increments `ζ` started at `(0, 0)`. -/
def diffusiveWalk (σL σR : ℝ) (n : ℕ) (ζ : ℕ → Step) (t : ℝ≥0) : ℝ × ℝ :=
  (((ZwalkN ζ ⌊(n : ℝ≥0) * t⌋₊).1 : ℝ) / (σL * Real.sqrt n), ((ZwalkN ζ ⌊(n : ℝ≥0) * t⌋₊).2 : ℝ) / (σR * Real.sqrt n))

end BipolarBusemann

end

end
