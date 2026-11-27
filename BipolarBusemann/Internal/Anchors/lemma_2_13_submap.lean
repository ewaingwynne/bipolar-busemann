/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Infinite.betaL
public import BipolarBusemann.Frozen.Infinite.betaR
public import BipolarBusemann.Frozen.Infinite.faceLeftOf
public import BipolarBusemann.Frozen.Infinite.faceRightOf
public import BipolarBusemann.Frozen.Infinite.LeftFacesPlane
public import BipolarBusemann.Frozen.Infinite.RightFacesPlane
public import BipolarBusemann.Frozen.Infinite.pathTimes
import BipolarBusemann.Internal.Boundary.SubmapEdges

/-!
# Provider for `BipolarBusemann.lemma_2_13_submap`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_2_13_submap.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

On the oscillation event `OscZ ξ` (almost sure), which gives `VertexExh ξ` and the identification of the
boundaries with the `β` sequences (`lemma_2_13_boundaries` providers), the faces exist on both sides of
every edge (`FaceEx`), the time dictionary and the straddle lemma hold (`TD`, `Straddle`), and then
(F1)-(F6) follow (`SubmapFaces`, `SubmapEdges`, `StraddleBeta`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory Filter BipolarBusemann.Internal.LocalLimit.Exhaust

/-- Lemma 2.13, second part, with exactly the statement of the anchor. -/
theorem lemma_2_13_submap (W : BipolarBusemann.Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      BipolarBusemann.LeftFacesPlane ξ (BipolarBusemann.pathTimes ξ n) =
          {j | n < j ∧ ξ j ≠ BipolarBusemann.Step.east} ∧
      BipolarBusemann.RightFacesPlane ξ (BipolarBusemann.pathTimes ξ n) =
          {j | j ≤ n ∧ ξ j ≠ BipolarBusemann.Step.east} ∧
      {t : ℤ | n ≤ t} = {t | (t = n ∨ ∃ k : ℕ+, BipolarBusemann.betaR ξ n k = some t) ∨
        ((¬ ∃ k : ℕ+, BipolarBusemann.betaL ξ n k = some t) ∧
          ∃ j ∈ BipolarBusemann.LeftFacesPlane ξ (BipolarBusemann.pathTimes ξ n),
          BipolarBusemann.faceLeftOf ξ t = some j ∨ BipolarBusemann.faceRightOf ξ t = some j)} ∧
      {t : ℤ | t ≤ n} = {t | (t = n ∨ ∃ k : ℕ+, BipolarBusemann.betaL ξ n k = some t) ∨
        ((¬ ∃ k : ℕ+, BipolarBusemann.betaR ξ n k = some t) ∧
          ∃ j ∈ BipolarBusemann.RightFacesPlane ξ (BipolarBusemann.pathTimes ξ n),
          BipolarBusemann.faceLeftOf ξ t = some j ∨ BipolarBusemann.faceRightOf ξ t = some j)} ∧
      (∀ (k : ℕ+) (t : ℤ), BipolarBusemann.betaL ξ n k = some t → t < n) ∧
      (∀ (k : ℕ+) (t : ℤ), BipolarBusemann.betaR ξ n k = some t → n < t) := by
  filter_upwards [ae_oscZ W] with ξ hO n
  exact ⟨BipolarBusemann.leftFacesPlane_eq hO n, BipolarBusemann.rightFacesPlane_eq hO n,
    BipolarBusemann.edges_right_eq hO n, BipolarBusemann.edges_left_eq hO n,
    fun k t h => BipolarBusemann.betaL_lt hO n k t h,
    fun k t h => BipolarBusemann.betaR_gt hO n k t h⟩

end BipolarBusemann.Internal

end
