module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasRegionCert
public import BipolarBusemann.Internal.Section4.HalfPlaneVertex
public import BipolarBusemann.Internal.Boundary.Consume

/-!
# HREG-S2, part 8: the region certificate (S2f), soundness half — uniform stage facts

All statements here hold for every start `a ≤ 0` (no "eventually"); `s = m_{a,0} = stage η a (-a).toNat`.

* `endId_eq_of_glue`: two endpoints glued in the plane have the same vertex id in every stage containing both
  (the vertex embedding of `EmbV.run` is injective).
* `no_stub_into`, `no_missing_in`: no stub of `UR (m_{a,0})` enters `x̄₁` or the tail of a past edge, and no
  missing edge enters a vertex that has a present incoming edge.
* `stage_isRightIn_plane`: a present incoming dart of `m_{a,0}` with a recorded right face whose left neighbour
  is not a present incoming dart is the plane rightmost incoming edge.
* `stSel_plane`: the stage selector returns the plane rightmost incoming edge.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter KState Relation Internal.Section4 Internal.LocalLimit.Ball
  Internal.LocalLimit.Exhaust Internal.Quadrant

/-- Glued endpoints have the same vertex id in every stage containing both. -/
theorem endId_eq_of_glue {η : ℤ → Step} {a : ℤ} {p q : ℤ × Bool} (hp : a ≤ p.1) (hq : a ≤ q.1)
    (h : Glue η p q) :
    endId (shiftSeq η a) (p.1 - a).toNat p.2 = endId (shiftSeq η a) (q.1 - a).toNat q.2 := by
  obtain ⟨a₀, ha₀, he⟩ := h
  have hp0 : a₀ ≤ p.1 := le_trans ha₀ (min_le_left _ _)
  have hq0 : a₀ ≤ q.1 := le_trans ha₀ (min_le_right _ _)
  set a' : ℤ := min a a₀ with ha'
  have h1 : a' ≤ a := min_le_left _ _
  have h2 : a' ≤ a₀ := min_le_right _ _
  have he' := glue_mono η a₀ a' h2 p.1 q.1 hp0 hq0 p.2 q.2 he
  set K : ℕ := max (p.1 - a).toNat (q.1 - a).toNat with hK
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run (ζ := shiftSeq η a) (ζ' := shiftSeq η a') (a - a').toNat
    (shiftSeq_shift η h1) K
  have key : ∀ (i : ℕ) (σ : Bool), i ≤ K →
      ψ (endId (shiftSeq η a) i σ) = endId (shiftSeq η a') ((a - a').toNat + i) σ ∧
        endId (shiftSeq η a) i σ < (stageN (shiftSeq η a) K).nv := by
    intro i σ hi
    have hlt := lamId_lt_ext (shiftSeq η a) hi
    have hnv := (good_stageN (shiftSeq η a) K).inv.wf.edge_lt hlt
    rw [endId_eq_edge_ends (shiftSeq η a) hi σ,
      endId_eq_edge_ends (shiftSeq η a') (show (a - a').toNat + i ≤ (a - a').toNat + K by omega) σ,
      ← hlam i hi]
    cases σ
    · exact ⟨by simpa using (hV.emb.loc.tail _ hlt).symm, by simpa using hnv.1⟩
    · exact ⟨by simpa using (hV.emb.loc.head _ hlt).symm, by simpa using hnv.2⟩
  obtain ⟨k1, l1⟩ := key (p.1 - a).toNat p.2 (le_max_left _ _)
  obtain ⟨k2, l2⟩ := key (q.1 - a).toNat q.2 (le_max_right _ _)
  refine hV.inj _ _ l1 l2 ?_
  rw [k1, k2]
  have e1 : (a - a').toNat + (p.1 - a).toNat = (p.1 - a').toNat := by omega
  have e2 : (a - a').toNat + (q.1 - a).toNat = (q.1 - a').toNat := by omega
  rw [e1, e2]
  exact he'

/-- No stub of `UR (m_{a,0})` enters `x̄₁` or the tail of a past edge. -/
theorem no_stub_into {η : ℤ → Step} (hR : PlaneReg η) {a : ℤ} (ha : a ≤ 0) {p : ℤ × Bool}
    (hp : p = (0, true) ∨ (p.2 = false ∧ a ≤ p.1 ∧ p.1 ≤ 0)) {i : ℕ} (hi : (-a).toNat < i)
    (hu : lamId (shiftSeq η a) i ∈ (stage η a (-a).toNat).UR) :
    endId (shiftSeq η a) i true ≠ endId (shiftSeq η a) (p.1 - a).toNat p.2 := by
  intro heq
  have hg : Glue η (a + (i : ℤ), true) p := by
    refine ⟨a, le_min (by simp) (by rcases hp with rfl | ⟨-, h, -⟩ <;> simp_all), ?_⟩
    show endId (shiftSeq η a) (a + (i : ℤ) - a).toNat true = endId (shiftSeq η a) (p.1 - a).toNat p.2
    have e1 : (a + (i : ℤ) - a).toNat = i := by omega
    rw [e1]; exact heq
  rcases hp with rfl | ⟨hp2, hpa, hp0⟩
  · have hur : a + (i : ℤ) ∈ urTimes η a (-a).toNat := by
      refine ⟨_, hu, evLim_of_eventually _ _ (eventually_atTop.2 ⟨i, fun k' hk' => ?_⟩)⟩
      exact planeEdgeTime_lamId η a hk'
    have hU := bdy_U3 η hR.osc 0
    have hmem : a + (i : ℤ) ∈ {t | ∃ a ≤ 0, t ∈ urTimes η a (0 - a).toNat} :=
      ⟨a, ha, by rwa [zero_sub]⟩
    rw [hU] at hmem
    obtain ⟨k, hk⟩ := hmem
    obtain ⟨hreach, -⟩ := rightPath_reach ((k : ℕ) - 1) (0, true) (a + (i : ℤ)) hk
    exact hR.acyc _ (TransGen.tail' hreach ⟨a + (i : ℤ), rfl, Quot.sound hg⟩)
  · obtain ⟨j, σ⟩ := p
    simp only at hp2 hpa hp0
    subst hp2
    have := glue_head_tail_lt hR hg
    omega

/-- No missing edge enters a vertex of the path that has a present incoming edge. -/
theorem no_missing_in {η : ℤ → Step} (hR : PlaneReg η) {a : ℤ} (ha : a ≤ 0) {p : ℤ × Bool}
    (hp : p = (0, true) ∨ (p.2 = false ∧ a ≤ p.1 ∧ p.1 ≤ 0)) {f : ℕ}
    (hf : f < (stage η a (-a).toNat).E.length) (hfp : ((stage η a (-a).toNat).edge f).missing = false)
    (hfh : ((stage η a (-a).toNat).edge f).head = endId (shiftSeq η a) (p.1 - a).toNat p.2)
    {n : ℕ} (hn : n < 2 * (stage η a (-a).toNat).E.length)
    (hnv : (stage η a (-a).toNat).vt n = endId (shiftSeq η a) (p.1 - a).toNat p.2) (hodd : n % 2 = 1) :
    ((stage η a (-a).toNat).edge (n / 2)).missing = false := by
  by_contra hm
  have hm' : ((stage η a (-a).toNat).edge (n / 2)).missing = true := by simpa using hm
  have hlt : n / 2 < (stageN (shiftSeq η a) (-a).toNat).E.length := by
    change n < 2 * (stageN (shiftSeq η a) (-a).toNat).E.length at hn
    omega
  have hvn : (stage η a (-a).toNat).vt n = ((stage η a (-a).toNat).edge (n / 2)).head := by
    unfold KState.vt
    simp [hodd]
  rcases (good_stage η a (-a).toNat).geo.miss _ hlt hm' with hu | hl
  · have hu0 : n / 2 ∈ (stage η a (0 - a).toNat).UR := by rwa [zero_sub]
    obtain ⟨t, ht⟩ := bdy_E1 η hR.osc 0 a ha _ hu0
    obtain ⟨hat, hlam⟩ := lamId_of_evLim_planeEdgeTime ht
    have hi : (-a).toNat < (t - a).toNat := by
      by_contra hc
      exact ur_not_lam_le (shiftSeq η a) (-a).toNat _ hu (t - a).toNat (by omega) hlam
    refine no_stub_into hR ha hp hi (by rw [hlam]; exact hu) ?_
    rw [← hnv, hvn, ← edge_head_lamId (shiftSeq η a) (le_refl (t - a).toNat), hlam]
    exact (stageN_edge_ends (shiftSeq η a) (le_of_lt hi) hlt).2
  · have := ((inv_stage η a (-a).toNat).lowerLeft_source hl hf hfp).2
    exact this (by rw [hfh, ← hnv, hvn])

/-- A present incoming dart of `m_{a,0}` off the outer cycle whose left neighbour is not a present incoming
dart is the plane rightmost incoming edge of its vertex. -/
theorem stage_isRightIn_plane {η : ℤ → Step} {a : ℤ} {i0 : ℕ} (hi0 : i0 ≤ (-a).toNat)
    {σ0 : Bool} {e : ℕ} (he : e < (stage η a (-a).toNat).E.length)
    (hep : ((stage η a (-a).toNat).edge e).missing = false)
    (hhead : ((stage η a (-a).toNat).edge e).head = endId (shiftSeq η a) i0 σ0)
    (hri : (stage η a (-a).toNat).isRightIn (2 * e + 1) = true)
    (hno : 2 * e + 1 ∉ (stage η a (-a).toNat).outerCycle)
    (hstub : ∀ n, n < 2 * (stage η a (-a).toNat).E.length →
      (stage η a (-a).toNat).vt n = endId (shiftSeq η a) i0 σ0 → n % 2 = 1 →
      ((stage η a (-a).toNat).edge (n / 2)).missing = false)
    {t : ℤ} (ht : rightInPlane η (a + (i0 : ℤ)) σ0 = some t) :
    a ≤ t ∧ e = lamId (shiftSeq η a) (t - a).toNat := by
  have h' := ht
  unfold rightInPlane planeLim at h'
  have h1 := evLimBot_some_ev h'
  obtain ⟨a', ha1, haa, haj⟩ :=
    (h1.and ((eventually_le_atBot a).and (eventually_le_atBot (a + (i0 : ℤ))))).exists
  rw [if_pos haj] at ha1
  obtain ⟨k', hk1, hk2⟩ := ((evLim_some_ev ha1).and
    (eventually_ge_atTop ((a + (((-a).toNat : ℕ) : ℤ) - a').toNat))).exists
  obtain ⟨e', he', hi⟩ := Option.bind_eq_some_iff.mp hk1
  cases hc : edgeTime (shiftSeq η a') k' e' with
  | none => simp [hc] at hi
  | some i' =>
    simp only [hc] at hi
    have hti : a' + (i' : ℤ) = t := by simpa using hi
    obtain ⟨hik, hlam'⟩ := edgeTime_some (shiftSeq η a') hc
    obtain ⟨π, ψ, hL, hinj, hlam, hend⟩ := exists_loc_embed_end η haa
      (show a + (((-a).toNat : ℕ) : ℤ) ≤ a' + (k' : ℤ) by omega)
    have hs := good_stage η a (-a).toNat
    have hS := good_stage η a' k'
    have hd : 2 * e + 1 < 2 * (stage η a (-a).toNat).E.length := by omega
    have e2 : (2 * e + 1) / 2 = e := by omega
    have hvd : (stage η a (-a).toNat).vt (2 * e + 1) = endId (shiftSeq η a) i0 σ0 := by
      rw [vt_bwd]; exact hhead
    have hψ : endId (shiftSeq η a') (a + (i0 : ℤ) - a').toNat σ0 =
        ψ (endId (shiftSeq η a) i0 σ0) := by
      have := hend i0 hi0 σ0
      have e3 : (a + (i0 : ℤ) - a').toNat = (a - a').toNat + i0 := by omega
      rw [e3]; exact this
    rw [hψ] at he'
    have hpbs : (stage η a (-a).toNat).presentBwd (2 * e + 1) = true :=
      (presentBwd_iff hd).2 ⟨by omega, by rw [e2]; exact hep⟩
    have hvS : (stage η a' k').vt (pD π (2 * e + 1)) = ψ (endId (shiftSeq η a) i0 σ0) := by
      rw [vt_pD hL hd, hvd]
    have hpb : (stage η a' k').presentBwd (pD π (2 * e + 1)) = true := by
      rw [presentBwd_pD hL hd (by rw [e2]; exact hep)]; exact hpbs
    have hln := leftNb_transport hs hS hL hd hno
    have hriS : (stage η a' k').isRightIn (pD π (2 * e + 1)) = true := by
      unfold KState.isRightIn at hri ⊢
      rw [hpb, hln]
      rw [hpbs, decide_eq_false hno] at hri
      cases hn : (stage η a (-a).toNat).leftNb (2 * e + 1) with
      | none => rw [hn] at hri; simp at hri
      | some n =>
        rw [hn] at hri
        simp only [Bool.true_and, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
          Bool.not_eq_eq_eq_not, Bool.not_true] at hri
        simp only [Option.map_some, Bool.true_and, Bool.or_eq_true, beq_iff_eq,
          Bool.not_eq_eq_eq_not, Bool.not_true]
        right
        rcases hri with rfl | hnp
        · left; rfl
        · right
          have hr : (stage η a (-a).toNat).rotIter? 1 (2 * e + 1) = some n := by
            simp [KState.rotIter?, hn]
          obtain ⟨hnl, hnv⟩ := rotIter_vt hs 1 _ hd n hr
          by_cases hodd : n % 2 = 1
          · have := hstub n hnl (by rw [hnv, hvd]) hodd
            rw [(presentBwd_iff hnl).2 ⟨hodd, this⟩] at hnp
            simp at hnp
          · unfold KState.presentBwd
            rw [pD_mod]
            have : n % 2 = 0 := by omega
            simp [this]
    have he'' : pickE (((stage η a' k').inDarts (ψ (endId (shiftSeq η a) i0 σ0))).filter
        (stage η a' k').isRightIn) = some e' := he'
    generalize hLs : ((stage η a' k').inDarts (ψ (endId (shiftSeq η a) i0 σ0))).filter
        (stage η a' k').isRightIn = L at he''
    rcases L with _ | ⟨dS, _ | ⟨d2, l⟩⟩
    · simp [pickE] at he''
    · simp only [pickE, Option.some.injEq] at he''
      have hmem : pD π (2 * e + 1) ∈ [dS] := by
        rw [← hLs]
        exact List.mem_filter.2 ⟨mem_inDarts.2 ⟨pD_lt hL.lt hd, hpb, hvS⟩, hriS⟩
      have hdS : pD π (2 * e + 1) = dS := by simpa using hmem
      have h3 : π e = e' := by rw [← he'', ← hdS, pD_div, e2]
      obtain ⟨i1, hi1, hl1⟩ := present_is_lam (shiftSeq η a) (-a).toNat e he hep
      rw [← hl1, hlam i1 hi1, ← hlam'] at h3
      have := lamId_inj _ h3
      refine ⟨by omega, ?_⟩
      rw [← hl1]
      congr 1
      omega
    · simp [pickE] at he''

/-- The stage selector returns the plane rightmost incoming edge (for every start `a ≤ 0`). -/
theorem stSel_plane {η : ℤ → Step} (hR : PlaneReg η) {a : ℤ} (ha : a ≤ 0) {p : ℤ × Bool}
    (hp : p = (0, true) ∨ (p.2 = false ∧ a ≤ p.1 ∧ p.1 ≤ 0)) {e : ℕ}
    (h : stSel (stage η a (-a).toNat) (endId (shiftSeq η a) (p.1 - a).toNat p.2) = some e) {t : ℤ}
    (ht : rightInPlane η p.1 p.2 = some t) : a ≤ t ∧ e = lamId (shiftSeq η a) (t - a).toNat := by
  obtain ⟨hel, hep, heh, hri, hface⟩ := stSel_spec h
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hface
  obtain ⟨rl, hrl, hd, -⟩ := faceIdOfDart_spec hf
  have hno := outer_disjoint_face (good_stage η a (-a).toNat) hrl hd
  have hpa : a ≤ p.1 ∧ p.1 ≤ 0 := by
    rcases hp with rfl | ⟨-, h1, h2⟩
    · exact ⟨ha, le_rfl⟩
    · exact ⟨h1, h2⟩
  have e0 : a + (((p.1 - a).toNat : ℕ) : ℤ) = p.1 := by omega
  exact stage_isRightIn_plane (show (p.1 - a).toNat ≤ (-a).toNat by omega) hel hep heh hri hno
    (fun n hn hnv hodd => no_missing_in hR ha hp hel hep heh hn hnv hodd) (by rw [e0]; exact ht)

end BipolarBusemann

end
