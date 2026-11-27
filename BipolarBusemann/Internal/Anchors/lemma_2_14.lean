/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_dual
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.LocalMap_mirror
public import BipolarBusemann.Frozen.Local.Weights_IsPlaneLaw
import BipolarBusemann.Internal.LocalLimit.Reflect

/-!
# Provider for `BipolarBusemann.lemma_2_14`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_2_14.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Lemma 2.14: the mirror image of the `Ω` plane law is the `Ω*` plane law. -/
theorem lemma_2_14 (W : Weights) (μ μ' : Measure LocalMap) (hμ : W.IsPlaneLaw μ)
    (hμ' : W.dual.IsPlaneLaw μ') : μ.map LocalMap.mirror = μ' :=
  BipolarBusemann.Internal.LocalLimit.Reflect.lemma_2_14 W μ μ' hμ hμ'

end BipolarBusemann.Internal

end
