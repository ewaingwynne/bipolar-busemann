/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMapOn
public import BipolarBusemann.Frozen.Local.RFMap
public import BipolarBusemann.Frozen.Local.rfSetoid
public import BipolarBusemann.Frozen.Local.BallClass

/-!
# `instCountableBallClass`: There are countably many ball classes
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- There are countably many ball classes (finitely many rooted flagged rotation systems on each `Fin N`).
Source: `paper.txt:L927`. -/
instance instCountableBallClass : Countable BallClass := by
  have : Countable (Σ N, RFMap N) := by
    refine @instCountableSigma _ _ _ fun N => ?_
    have : Finite (RFMap N) := by
      refine Finite.of_injective
        (fun A : RFMap N => (A.edgeInv, A.rot, A.missing, A.tail, A.root)) ?_
      rintro ⟨a1, b1, c1, d1, e1, f1, g1, h1, i1, j1⟩ ⟨a2, b2, c2, d2, e2, f2, g2, h2, i2, j2⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
    exact Finite.to_countable
  unfold BallClass; infer_instance

end BipolarBusemann

end

end
