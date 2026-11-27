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
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nu

/-!
# `Weights.sigmaR`: The standard deviation `σ_R` of `R` for
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The standard deviation `σ_R` of `R` for `(L, R) ∼ ν` (`paper.txt:L1805-1811`). -/
def Weights.sigmaR (W : Weights) : ℝ :=
  Real.sqrt (ProbabilityTheory.variance (fun s : Step => ((s.vec.2 : ℤ) : ℝ)) W.nu)

end BipolarBusemann

end

end
