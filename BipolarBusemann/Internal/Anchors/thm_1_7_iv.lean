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
import BipolarBusemann.Internal.Section4.Thm17Main

/-!
# Provider for `BipolarBusemann.thm_1_7_iv`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/thm_1_7_iv.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Two positive-probability events for the quadrant walk `Zhat (shiftSeq ξ 0)` (probability identity of Lemma 3.14,
`quadrantLaw_cyl_inter_quadB`, transferred by BR1): the first bead is a single edge (then `X(1) = -1`), and the first bead
is a single face `(a, b)` with `ω_{a,b} ≠ 0`, `a > b` (LDP) or `a < b` (SDP) (then `X(1) ≤ b - 1 - a < -1`, resp.
`X(1) ≥ b - 1 - a ≥ 0`); such a face exists by (1.3), (1.4).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Theorem 1.7(iv), with exactly the statement of the anchor. -/
theorem thm_1_7_iv (W : BipolarBusemann.Weights) (xdp : BipolarBusemann.XDPKind)
    (X : (ℤ → BipolarBusemann.Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannAlong xdp Set.univ (Set.mem_univ 0)
      (BipolarBusemann.shiftSeq ξ 0) (BipolarBusemann.xk (BipolarBusemann.shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => X ξ 1).support = {c} :=
  BipolarBusemann.Internal.Section4.t17_iv W xdp X hX hB

end BipolarBusemann.Internal
