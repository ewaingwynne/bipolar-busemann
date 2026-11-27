/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.Weights_massMn
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.LocalMap_ofRooted
public import BipolarBusemann.Frozen.Local.rfRootedAt

/-!
# `Weights.lawMnRooted`: The law, on `LocalMap`, of the random `Ω`-weighted bipolar-oriented planar map `M_n` with ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

open Classical in
/-- The law, on `LocalMap`, of the random `Ω`-weighted bipolar-oriented planar map `M_n` with boundary lengths `ℓ`, `r`
(Definition 1.3, (1.2)) rooted at the tail dart of a uniformly chosen edge (Proposition 2.11, `paper.txt:L918-935`):
`C⁻¹ ∑_{classes c} ω(c) · (average over the labelled representatives M of c of  n⁻¹ ∑_{edges e of M} δ_{(M, tail dart of e)})`.
The average over the labelled representatives of each class is normalised class by class (`Nat.card` of the fibre), so
no rigidity of the maps is used and no representative is chosen; the point of `LocalMap` of a finite rooted map is
`LocalMap.ofRooted`.  `C = 0` gives the zero measure (the premise `0 < C_{n,ℓ,r}` is carried by the statements). -/
def Weights.lawMnRooted (W : Weights) (n ℓ r : ℕ) : Measure LocalMap :=
  (W.massMn n ℓ r)⁻¹ • Measure.sum fun c : Mnlr n ℓ r => (weight W.ω c : ℝ≥0∞) •
    ((Nat.card {M : Rep n ℓ r // Quotient.mk (isoSetoid n ℓ r) M = c} : ℝ≥0∞)⁻¹ •
      Measure.sum fun M : {M : Rep n ℓ r // Quotient.mk (isoSetoid n ℓ r) M = c} =>
        (n : ℝ≥0∞)⁻¹ • Measure.sum fun d : {d : Fin (2 * n) // M.1.1.tail d ∧ ¬ M.1.1.missing d} =>
          Measure.dirac (LocalMap.ofRooted (rfRootedAt M.1.1 d.1)))

end BipolarBusemann

end

end
