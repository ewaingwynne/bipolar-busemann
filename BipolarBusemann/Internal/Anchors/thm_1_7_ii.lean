/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
import BipolarBusemann.Frozen.Anchors.lemma_4_7
import BipolarBusemann.Internal.Section4.Thm17iLengths
import BipolarBusemann.Internal.Section4.SliceOuterHout

/-!
# Provider for `BipolarBusemann.thm_1_7_ii`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/thm_1_7_ii.lean`.

The increments `X(k) - X(k-1)` are a.s. the measurable functions `sliceIncr k` of the slices `G_k`
(`ae_increment_eq_slice_of_outer` with the outer-face description `ae_hout`), and the slices are i.i.d. by the sealed
`lemma_4_7` (q = L); `thm_1_7_ii_of_lemma47` pushes this through `sliceIncr`.
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory ProbabilityTheory BipolarBusemann

/-- Theorem 1.7(ii), with exactly the statement of the anchor. -/
theorem thm_1_7_ii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ) :=
  BipolarBusemann.Internal.Section4.thm_1_7_ii_of_lemma47 W xdp true X hX hB
    (BipolarBusemann.lemma_4_7 W xdp true) (BipolarBusemann.Internal.Section4.ae_hout W xdp true)

end BipolarBusemann.Internal
