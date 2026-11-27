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
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Walk.partSum
public import BipolarBusemann.Frozen.Infinite.Weights_U

/-!
# `IsQuadrantLaw`: `μ` is the law of the first `n` steps of the walk
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `μ` is the law of the first `n` steps of the walk `Ẑ = (L̂, R̂)` conditioned to keep its first coordinate
non-negative, started from `(x, y)`, for every `n`, as an h-transform of the free walk with the function `U`
((3.3)-(3.4), `paper.txt:L1427-1446`): for every word `w = (w_1, …, w_n)` of steps,
`μ {first n steps = w} = (∏ ν(w_i)) · U(x + L_w(n)) / U(x) · 1{x + L_w(j) ≥ 0 for all j ≤ n}`,
`L_w(j)` the first coordinate of the sum of the first `j` steps.  (The starting height `y` of `R̂` does not
affect the law of the steps.)  It is a predicate on measures on `ℕ → Step`; existence and uniqueness of such
a `μ` is a separate statement. -/
def IsQuadrantLaw (W : Weights) (x : ℕ) (μ : Measure (ℕ → Step)) : Prop :=
  ∀ w : List Step, μ {ζ | ∀ i (h : i < w.length), ζ i = w[i]} =
    if ∀ j ≤ w.length, 0 ≤ (x : ℤ) + (partSum w j).1 then
      (w.map fun s => W.nu {s}).prod * (W.U (((x : ℤ) + (partSum w w.length).1).toNat : ℝ≥0) / W.U (x : ℝ≥0))
    else 0

end BipolarBusemann

end

end
