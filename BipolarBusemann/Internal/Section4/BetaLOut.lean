module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaLShape
public import BipolarBusemann.Internal.LocalLimit.PropsInOut
public import BipolarBusemann.Internal.Infinite.PlaneConst
public import BipolarBusemann.Internal.Infinite.OrbitVtx
public import BipolarBusemann.Internal.KMSW.QKMap
public import BipolarBusemann.Internal.KMSW.QIsQMain
public import BipolarBusemann.Internal.KMSW.QMap

/-!
# Lemma 4.2 helpers (packet B2-pre): existence of the leftmost out-edge at an interior vertex

For an interior vertex `endId ζ t σ` of the stage `stageN ζ k`, the selector `KState.leftOut` returns an
edge, and that edge has a time (`leftOut_exists_of_interior`).  The proof reads the vertex in the
completed map `kmapQ`, where `FaceShape.leftmost_out_unique` applies.
-/

@[expose] public section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

open KState BipolarBusemann.Internal.LocalLimit.PropsInOut

theorem leftOut_exists_of_interior (ζ : ℕ → Step) {t k : ℕ} (ht : t ≤ k) (σ : Bool)
    (hv : IntV (stageN ζ k) (endId ζ t σ)) :
    ∃ e i, (stageN ζ k).leftOut (endId ζ t σ) = some e ∧ edgeTime ζ k e = some i := by
  set s := stageN ζ k with hsdef
  set v := endId ζ t σ with hvdef
  have hs : Good s := good_stageN ζ k
  have hQ := isQ_kmapQ hs (qExtra_stageN ζ k)
  have hF := QMap.fsHyp_of_isQ hQ
  -- an out-dart and an in-dart at `v`
  obtain ⟨i, hi, hie⟩ := exists_out ζ ht σ hv
  obtain ⟨i', hi', hie'⟩ := exists_in ζ ht σ hv
  have hl1 : 2 * lamId ζ i < 2 * s.E.length := by
    have : lamId ζ i < s.E.length := lt_of_lt_of_le (lamId_lt ζ i) (stageN_E_mono ζ hi)
    omega
  have hl2 : 2 * lamId ζ i' + 1 < 2 * s.E.length := by
    have : lamId ζ i' < s.E.length := lt_of_lt_of_le (lamId_lt ζ i') (stageN_E_mono ζ hi')
    omega
  set x : Fin (2 * s.E.length) := ⟨2 * lamId ζ i, hl1⟩ with hx
  set z : Fin (2 * s.E.length) := ⟨2 * lamId ζ i' + 1, hl2⟩ with hz
  have hxv : s.vt x.1 = v := by
    show s.vt (2 * lamId ζ i) = v
    rw [vt_fwd, hvdef, ← hie, endId_eq_edge_ends ζ hi false]
    rfl
  have hzv : s.vt z.1 = v := by
    show s.vt (2 * lamId ζ i' + 1) = v
    rw [vt_bwd, hvdef, ← hie', endId_eq_edge_ends ζ hi' true]
    rfl
  have hxz : (kmapCM s hs).rot.SameCycle x z := (Good.vt_eq_iff hs).mp (hxv.trans hzv.symm)
  have hxt : (kmapQ s hs).B.tail x := by
    show x.1 % 2 = 0; simp [hx]
  have hzt : ¬ (kmapQ s hs).B.tail z := by
    show ¬ (z.1 % 2 = 0); simp [hz]
  obtain ⟨d, hdt, hxd, hdn, huniq⟩ := FaceShape.leftmost_out_unique hF hxt hzt hxz
  have hdv : s.vt d.1 = v := (Good.vt_eq_iff hs).mpr hxd |>.symm.trans hxv
  -- presentFwd at the vertex
  have hpf : ∀ d' : Fin (2 * s.E.length), s.vt d'.1 = v → (s.presentFwd d'.1 = true ↔ d'.1 % 2 = 0) := by
    intro d' hd'
    rw [presentFwd_iff d'.2]
    exact ⟨fun h => h.1, fun h => ⟨h, IntV.present hs hv hd' d'.2⟩⟩
  have hrotv : ∀ d' : Fin (2 * s.E.length), s.vt d'.1 = v → s.vt ((kmapCM s hs).rot d').1 = v := by
    intro d' hd'
    rw [Good.vt_rot hs d']; exact hd'
  -- the filter
  have hmem : ∀ y, y ∈ (s.outDarts v).filter s.isLeftOut ↔ y = d.1 := by
    intro y
    simp only [List.mem_filter, mem_outDarts]
    constructor
    · rintro ⟨⟨hy, hpy, hvy⟩, hly⟩
      set Y : Fin (2 * s.E.length) := ⟨y, hy⟩ with hY
      have hYev : Y.1 % 2 = 0 := (hpf Y hvy).mp hpy
      have hnot : y ∉ s.outerCycle := IntV.not_outer hv hvy
      have hxY : (kmapCM s hs).rot.SameCycle x Y := (Good.vt_eq_iff hs).mp (hxv.trans hvy.symm)
      unfold KState.isLeftOut at hly
      rw [leftNb_eq_rot hs Y] at hly
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        Bool.not_eq_true'] at hly
      have hYn : ¬ (kmapQ s hs).B.tail ((kmapCM s hs).rot Y) := by
        rcases hly.2 with h | h | h
        · exact absurd h hnot
        · exfalso
          have hfix : (kmapCM s hs).rot Y = Y := Fin.ext h
          have := (hxY.symm.eq_of_left hfix)
          have hYz : (kmapCM s hs).rot.SameCycle Y z := hxY.symm.trans hxz
          have := hYz.eq_of_left hfix
          rw [← this] at hzt
          exact hzt (show Y.1 % 2 = 0 from hYev)
        · intro hh
          have := (hpf _ (hrotv Y hvy)).mpr hh
          rw [h] at this; exact absurd this (by simp)
      exact congrArg Fin.val (huniq Y (show Y.1 % 2 = 0 from hYev) hxY hYn)
    · rintro rfl
      refine ⟨⟨d.2, (hpf d hdv).mpr hdt, hdv⟩, ?_⟩
      unfold KState.isLeftOut
      rw [leftNb_eq_rot hs d]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        Bool.not_eq_true']
      refine ⟨(hpf d hdv).mpr hdt, Or.inr (Or.inr ?_)⟩
      by_contra hh
      apply hdn
      have : s.presentFwd ((kmapCM s hs).rot d).1 = true := by simpa using hh
      exact (hpf _ (hrotv d hdv)).mp this
  have hnd := (outDarts_nodup s v).filter s.isLeftOut
  have hfil : (s.outDarts v).filter s.isLeftOut = [d.1] := by
    generalize (s.outDarts v).filter s.isLeftOut = L at hmem hnd
    rcases L with _ | ⟨a, tl⟩
    · exact absurd ((hmem _).mpr rfl) (by simp)
    · have ha : a = d.1 := (hmem a).mp (by simp)
      subst ha
      have : tl = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro y hy
        have := (hmem y).mp (by simp [hy])
        subst this
        exact (List.nodup_cons.mp hnd).1 hy
      rw [this]
  have hel : d.1 / 2 < s.E.length := by have := d.2; omega
  have hem : (s.edge (d.1 / 2)).missing = false := IntV.present hs hv hdv d.2
  obtain ⟨i2, -, hi2⟩ := edgeTime_present ζ k hel hem
  exact ⟨d.1 / 2, i2, by unfold KState.leftOut; rw [hfil], hi2⟩

end BipolarBusemann

end
