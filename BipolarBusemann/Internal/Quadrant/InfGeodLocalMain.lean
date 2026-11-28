module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodLocalStage
public import BipolarBusemann.Internal.Quadrant.InfGeodMain

/-!
# The local rule for the leftmost geodesic (`left = true`) (packet G4c, part 11)

`localOut_true`: `LocalOut ζ X true` holds for every good sample path, i.e. the rightmost directed path
of a frame follows `rightOutHalf`.  `lemma_3_6_HP_true` is Lemma 3.6 for the corrected definitions in the
case `left = true`.
-/

@[expose] public section

noncomputable section

open scoped Classical MeasureTheory

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step}

theorem rightOutHalf_of_stage {m : ℕ} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1))
    (hB : ζ ∈ quadB (m + 1)) {v e : ℕ} (hv : v < (stageN ζ m).nv) (hvc : v ≠ endId ζ (m + 1) false)
    (h : (stageN ζ m).rightOut v = some e) : rightOutHalf ζ v = some e := by
  apply evLim_eq_some
  filter_upwards [Filter.eventually_ge_atTop m] with k hk
  exact rightOut_persist hL hA hB hv hvc h hk

theorem localOut_true (hg : BeadGood ζ) (X : XDPKind) : LocalOut ζ X true := by
  intro x m0 b hc0 m hm hc F r hr
  have hR : IsRightmostDirected F.bm.M (vmap F.hR b.xv) F.t (b.Lx.map F.ι) F.R := F.hRext
  have hs : IsSourceV F.bm.M (vmap F.hR b.s) := F.hlink.src _ b.hs
  have hLx := lift_dartPath F.hR b.hLx
  have hst := rightOut_of_rightmost F.bm.hb F.bm.K hs F.ht hLx hR hr
  have hrt := (hR.1.1.1 r hr).2
  simp only [if_true]
  refine rightOutHalf_of_stage hg.1 hc.1 hc.2 (vid_lt F.bm.K _) ?_ hst
  intro hcon
  have := (isSinkV_iff_vid hg.1 hc.1 F.bm.K (dartTailVertex F.bm.M r)).mpr hcon
  exact this ⟨dartHeadVertex F.bm.M r, r, (hR.1.1.1 r hr).1, hrt, rfl, rfl⟩

/-- **Lemma 3.6 for the corrected definitions, `left = true`.** -/
theorem lemma_3_6_HP_true (W : Weights) (μ : MeasureTheory.Measure (ℕ → Step))
    (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind) :
    ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p, IsQMostGeodesicHP true xdp ζ x p :=
  lemma_3_6_HP_of_localOut W μ hμ xdp true (fun ζ hg => localOut_true hg xdp)

end BipolarBusemann.Internal.Quadrant

end
