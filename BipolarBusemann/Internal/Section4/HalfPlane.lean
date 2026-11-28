module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HalfPlaneEdge
public import BipolarBusemann.Internal.Section4.HalfPlaneFace
public import BipolarBusemann.Frozen.Walk.Weights_lawZ

/-!
# Half-plane dictionary (packet BH1)

The half-plane map `M_{n,∞}` (the stages `stage (shiftSeq ξ n)`) is the plane map `M_{-∞,∞}` restricted to
the times `≥ n`.  Everything here is deterministic: the almost sure statements hold for every `ξ`.

* `bh_endId`: the vertex ids of `M_{n,∞}` are the `Glue`-classes of the plane.  The hard direction
  (vertices of `M_{n,∞}` are not identified further in the plane) is the injectivity of the vertex map of the
  stage embeddings, `endId_eq_of_embed` (invariant `KState.EmbV`).
* `halfToPlaneAt`: the edges.  The arrows of `HalfPlane (shiftSeq ξ n)` between used ids correspond to the arrows of
  `PlaneSubV ξ {t | n ≤ t}` (`λ_k ↔ λ_{n+k}`), and the vertex map is injective on used ids.
* `faceSideHalf_eq_plane`: the faces.  The face on a side of `λ_k` in `M_{n,∞}` is the plane face on the same side
  of `λ_{n+k}` if it is created at a time `> n`, and `none` (external in `M_{n,∞}`) otherwise.
* `HalfToPlane W` packages edges and faces, and `halfToPlane` proves it.
-/

@[expose] public section

namespace BipolarBusemann

open MeasureTheory

/-- **BH1, vertices.**  Almost surely, for all `n`, the vertex ids of the half-plane map `M_{n,∞}` coincide exactly when the
corresponding endpoints are glued in the whole-plane map. -/
theorem bh_endId (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (n : ℤ) (k k' : ℕ) (σ σ' : Bool),
    endId (shiftSeq ξ n) k σ = endId (shiftSeq ξ n) k' σ' ↔ Glue ξ (n + k, σ) (n + k', σ') :=
  Filter.Eventually.of_forall fun ξ n k k' σ σ' => endId_eq_iff_glue ξ n k k' σ σ'

/-- **BH1, the half-plane map is the plane map restricted to the times `≥ n`.**  Almost surely, for all `n`: the
dictionary `HalfToPlaneAt ξ n` on vertices and edges (a vertex map, injective on used ids, with `λ_k ↦ λ_{n+k}` on arrows
between used ids), and the face on each side of each edge `λ_k` of `M_{n,∞}` is the plane face on the same side of `λ_{n+k}`
when created at a time `> n`, and `none` otherwise. -/
def HalfToPlane (W : Weights) : Prop := ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
  Nonempty (HalfToPlaneAt ξ n) ∧ ∀ (k : ℕ) (right : Bool),
    faceSideHalf (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) right =
      (faceSidePlane ξ (n + k) right).bind fun j =>
        if n < j then some (lamId (shiftSeq ξ n) (j - n).toNat) else none

/-- Non-vacuity: `HalfToPlane` holds for the real objects (deterministically). -/
theorem halfToPlane (W : Weights) : HalfToPlane W :=
  Filter.Eventually.of_forall fun ξ n =>
    ⟨⟨halfToPlaneAt ξ n⟩, fun k right => faceSideHalf_eq_plane ξ n k right⟩

end BipolarBusemann

end
