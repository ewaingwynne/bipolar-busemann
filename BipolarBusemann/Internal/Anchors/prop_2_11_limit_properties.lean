/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.ballOfPlane
public import BipolarBusemann.Frozen.Local.LocalMap_IsLocallyPlanar
public import BipolarBusemann.Frozen.Local.LocalMap_IsInfinite
public import BipolarBusemann.Internal.LocalLimit.ExhaustMain
public import BipolarBusemann.Internal.LocalLimit.PropsMain
public import BipolarBusemann.Internal.LocalLimit.PropsInOut
public import BipolarBusemann.Internal.LocalLimit.PropsGlue

/-!
# Provider for `BipolarBusemann.prop_2_11_limit_properties`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_2_11_limit_properties.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Almost surely `VertexExh ξ` holds (`Exhaust.ae_vertexExh`).  On it:

1. the plane map exists, its radius-`r` balls are the balls of finite planar stages (planar by
   `PropsBall.ball_isPlanar`) with more than `r` darts (`PropsMain.limit_exists_planar_infinite`);
2. every vertex is off the outer cycle of some stage, hence is neither the source nor the sink of the
   completed `Q`-map there and has an incoming and an outgoing present edge, which are `λ_i`'s
   (`PropsInOut.vtx_in_out`);
3. a closed path lies in one finite stage, which is acyclic (`PropsGlue.vtx_no_cycle`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal

/-- Proposition 2.11, third statement: the provider of the frozen anchor. -/
theorem prop_2_11_limit_properties (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, (∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.IsLocallyPlanar ∧ x.IsInfinite) ∧
      (∀ v : Vtx ξ, (∃ w : Vtx ξ, Nonempty (w ⟶ v)) ∧ (∃ w : Vtx ξ, Nonempty (v ⟶ w))) ∧
      (∀ (v : Vtx ξ) (p : Quiver.Path v v), p.length = 0) := by
  filter_upwards [LocalLimit.Exhaust.ae_vertexExh W] with ξ hV
  exact ⟨LocalLimit.PropsMain.limit_exists_planar_infinite hV,
    fun v => LocalLimit.PropsInOut.vtx_in_out ξ hV v,
    fun v p => LocalLimit.PropsGlue.vtx_no_cycle ξ v p⟩

end BipolarBusemann.Internal

end

end
