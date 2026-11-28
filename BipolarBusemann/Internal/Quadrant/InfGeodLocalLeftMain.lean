module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodLocalLeft
public import BipolarBusemann.Internal.Quadrant.InfGeodStableLeft
public import BipolarBusemann.Internal.Quadrant.InfGeodLocalMain

/-!
# The local rule for the rightmost geodesic (`left = false`) (packet G4c, part 14)

Mirror of `InfGeodLocalStage` and `InfGeodLocalMain`: `leftOut_of_leftmost`, `localOut_false`, and
`lemma_3_6_HP` (Lemma 3.6 for `IsQMostGeodesicHP`, both values of `left`).
-/

@[expose] public section

noncomputable section

open scoped Classical MeasureTheory

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem isLeftOut_kiso (K : KIso (stageN ζ m) M) (q : Fin N) :
    (stageN ζ m).isLeftOut (K.e q).1 = true ↔ M.tail q ∧
      (M.IsOuter q ∨ M.toCombinatorialMap.rot q = q ∨ ¬ M.tail (M.toCombinatorialMap.rot q)) := by
  have hp : (stageN ζ m).presentFwd (K.e q).1 = true ↔ M.tail q := (K.tail q).symm
  have hα : (K.e q).1 ∈ (stageN ζ m).outerCycle ↔ M.IsOuter q := (outer_iff_mem K q).symm
  have hn : (stageN ζ m).leftNb (K.e q).1 = some (K.e (M.toCombinatorialMap.rot q)).1 :=
    leftNb_kiso (KState.good_stageN ζ m) K q
  have e1 : (K.e (M.toCombinatorialMap.rot q)).1 = (K.e q).1 ↔ M.toCombinatorialMap.rot q = q :=
    ⟨fun h => K.e.injective (Subtype.ext h), fun h => by rw [h]⟩
  have e2 : (stageN ζ m).presentFwd (K.e (M.toCombinatorialMap.rot q)).1 = true ↔
      M.tail (M.toCombinatorialMap.rot q) := (K.tail _).symm
  unfold KState.isLeftOut
  rw [hn]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true']
  rw [hp, hα, e1]
  have e3 : (stageN ζ m).presentFwd (K.e (M.toCombinatorialMap.rot q)).1 = false ↔
      ¬ M.tail (M.toCombinatorialMap.rot q) := by
    rw [← e2]; simp
  rw [e3]

section

variable (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hb : IsBipolar M)
  (K : KIso (stageN ζ m) M)

include hb

/-- Every dart of the leftmost directed path is the leftmost out-dart of the stage at its tail. -/
theorem leftOut_of_leftmost {s x t : MapVertex M} {Lx R : List (Fin N)}
    (hs : IsSourceV M s) (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx)
    (hR : IsLeftmostDirected M x t Lx R) {r : Fin N} (hr : r ∈ R) :
    (stageN ζ m).leftOut (vid (KState.good_stageN ζ m) K (dartTailVertex M r)) =
      some (eid K r) := by
  obtain ⟨hl1, hl2⟩ := leftmost_local hb hs ht hLx hR hr
  have hrt : M.tail r := (hR.1.1.1 r hr).2
  have hmem : ∀ y, y ∈ ((stageN ζ m).outDarts
      (vid (KState.good_stageN ζ m) K (dartTailVertex M r))).filter (stageN ζ m).isLeftOut ↔
      y = (K.e r).1 := by
    intro y
    simp only [List.mem_filter, KState.mem_outDarts]
    constructor
    · rintro ⟨⟨hlt, hpf, hvt⟩, hro⟩
      set q := K.e.symm (⟨y, hlt⟩ : (stageN ζ m).Dart) with hq
      have hqy : (K.e q).1 = y := congrArg (fun z : (stageN ζ m).Dart => z.1)
        (K.e.apply_symm_apply (⟨y, hlt⟩ : (stageN ζ m).Dart))
      rw [← hqy] at hro hvt
      obtain ⟨hqt, hloc⟩ := (isLeftOut_kiso K q).mp hro
      have hv : dartTailVertex M q = dartTailVertex M r :=
        vid_inj (KState.good_stageN ζ m) K (by rw [vid_tail]; exact hvt)
      by_cases hqr : q = r
      · rw [← hqy, hqr]
      · exact absurd hloc (hl2 q hqt hv hqr)
    · rintro rfl
      refine ⟨⟨(K.e r).2, ?_, ?_⟩, ?_⟩
      · exact (K.tail r).mp hrt
      · rw [← vid_tail (KState.good_stageN ζ m) K r]
      · exact (isLeftOut_kiso K r).mpr ⟨hrt, hl1⟩
  have hnd := (KState.outDarts_nodup (stageN ζ m)
    (vid (KState.good_stageN ζ m) K (dartTailVertex M r))).filter (stageN ζ m).isLeftOut
  unfold KState.leftOut
  generalize ((stageN ζ m).outDarts (vid (KState.good_stageN ζ m) K (dartTailVertex M r))).filter
    (stageN ζ m).isLeftOut = L at hmem hnd
  have hL1 : L = [(K.e r).1] := by
    rcases L with _ | ⟨a, t⟩
    · exact absurd ((hmem _).mpr rfl) (by simp)
    · have ha : a = (K.e r).1 := (hmem a).mp (by simp)
      subst ha
      have : t = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro y hy
        have := (hmem y).mp (by simp [hy])
        subst this
        exact (List.nodup_cons.mp hnd).1 hy
      rw [this]
  rw [hL1]
  rfl


end

theorem localOut_false (hg : BeadGood ζ) (X : XDPKind) : LocalOut ζ X false := by
  intro x m0 b hc0 m hm hc F r hr
  have hR : IsLeftmostDirected F.bm.M (vmap F.hR b.xv) F.t (b.Lx.map F.ι) F.R := F.hRext
  have hs : IsSourceV F.bm.M (vmap F.hR b.s) := F.hlink.src _ b.hs
  have hLx := lift_dartPath F.hR b.hLx
  have hst := leftOut_of_leftmost F.bm.hb F.bm.K hs F.ht hLx hR hr
  have hrt := (hR.1.1.1 r hr).2
  simp only [Bool.false_eq_true, if_false]
  refine leftOutHalf_of_stage hg.1 hc.1 hc.2 (vid_lt F.bm.K _) ?_ hst
  intro hcon
  have := (isSinkV_iff_vid hg.1 hc.1 F.bm.K (dartTailVertex F.bm.M r)).mpr hcon
  exact this ⟨dartHeadVertex F.bm.M r, r, (hR.1.1.1 r hr).1, hrt, rfl, rfl⟩

/-- **Lemma 3.6 for the corrected definitions** (`IsQMostGeodesicHP`, i.e. the frozen
`IsQMostGeodesic` after the R6 re-freeze), for both `left`. -/
theorem lemma_3_6_HP (W : Weights) (μ : MeasureTheory.Measure (ℕ → Step))
    (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p, IsQMostGeodesicHP left xdp ζ x p := by
  cases left
  · exact lemma_3_6_HP_of_localOut W μ hμ xdp false (fun ζ hg => localOut_false hg xdp)
  · exact lemma_3_6_HP_true W μ hμ xdp

end BipolarBusemann.Internal.Quadrant

end
