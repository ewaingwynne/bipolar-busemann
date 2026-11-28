module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodLink

/-!
# Lemma 3.6 for the corrected definitions, reduced to the local selector rule (packet G4c, part 7)

`LocalOut ζ X left`: for every frame of every base, the darts of the extreme directed path `F.R` are the
darts selected by the half-plane selector (`rightOutHalf` for `left`, `leftOutHalf` otherwise) at their
tails.  `barrierLink_of_localOut` gives the barrier link, and `lemma_3_6_HP_of_localOut` is Lemma 3.6 for
`IsQMostGeodesicHP`, conditional on `LocalOut` for the good sample paths.
-/

@[expose] public section

noncomputable section

open scoped Classical MeasureTheory

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step}

/-- The local rule: the extreme directed path of a frame follows the half-plane selector. -/
def LocalOut (ζ : ℕ → Step) (X : XDPKind) (left : Bool) : Prop :=
  ∀ (x m0 : ℕ) (b : Base ζ x m0), IsCut ζ m0 → ∀ m, m0 + 1 ≤ m → IsCut ζ m →
    ∀ F : Frame b X left m, ∀ r ∈ F.R,
      (if left then rightOutHalf ζ else leftOutHalf ζ)
        (vid (KState.good_stageN ζ m) F.bm.K (dartTailVertex F.bm.M r)) = some (eid F.bm.K r)

theorem barrierLink_of_localOut (hg : BeadGood ζ) (X : XDPKind) (left : Bool)
    (hloc : LocalOut ζ X left) : BarrierLink ζ X left := by
  intro x m0 b hc0 m hm hc F e he
  have hxv := frame_vid hg b hc0 hm hc F
  have hl := hloc x m0 b hc0 m hm hc F
  cases left
  · have hR : IsDartPathFromTo F.bm.M (vmap F.hR b.xv) F.t F.R := F.hRext.1
    have := path_old_iff (leftOutHalf ζ) (leftPathHalf ζ)
      (fun v e h => leftOutHalf_spec ζ h) (fun v => rfl) (fun n v => rfl) hg.1 hc.1 hc.2 F.bm.K hxv
      F.ht hR (by simpa using hl) e he
    simpa [barrierEdges, leftPathEdgesHalf] using this
  · have hR : IsDartPathFromTo F.bm.M (vmap F.hR b.xv) F.t F.R := F.hRext.1
    have := path_old_iff (rightOutHalf ζ) (rightPathHalf ζ)
      (fun v e h => rightOutHalf_spec ζ h) (fun v => rfl) (fun n v => rfl) hg.1 hc.1 hc.2 F.bm.K hxv
      F.ht hR (by simpa using hl) e he
    simpa [barrierEdges, rightPathEdgesHalf] using this

/-- **Lemma 3.6 for the corrected definitions, conditional on the local selector rule.** -/
theorem lemma_3_6_HP_of_localOut (W : Weights) (μ : MeasureTheory.Measure (ℕ → Step))
    (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind) (left : Bool)
    (hloc : ∀ ζ, BeadGood ζ → LocalOut ζ xdp left) :
    ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p, IsQMostGeodesicHP left xdp ζ x p := by
  filter_upwards [ae_beadGood W hμ] with ζ hg x
  exact exists_unique_qmost_of_barrierLink hg xdp left
    (barrierLink_of_localOut hg xdp left (hloc ζ hg)) x

end BipolarBusemann.Internal.Quadrant

end
