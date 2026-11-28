module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasRegionStage
public import BipolarBusemann.Internal.Section4.GeoMeasRegionFace
public import BipolarBusemann.Internal.Section4.GeoQuad
public import BipolarBusemann.Internal.Section4.GeoVtx
public import BipolarBusemann.Internal.Section4.PlaneSubMain
public import BipolarBusemann.Internal.Transport.MirrorSelIn

/-!
# HREG-S2, part 5: the rightmost in-path of the past stage (S2d)

* `rightIn_restrict` (stage level): for two stages `s`, `S` of one run (`Loc s S id id`), if the vertex `v` is
  interior in `S`, no missing edge of `s` entering `v` is present in `S`, and the rightmost incoming edge of
  `v` in `S` is a present edge of `s`, then it is the rightmost incoming edge of `v` in `s`.  The incoming
  darts of `s` at `v` are on recorded faces, so their left neighbours are the same in `s` and `S`
  (`leftNb_transport`).
* `glue_head_tail_lt` (plane level): an edge entering the tail of `λ_t` is older than `λ_t`
  (`hat_no_past_out` and acyclicity).
* `stage_rightIn_tail`, `stage_rightIn_top`: the rightmost incoming edge at the tail of a past edge, and at
  `x̄₁`, is read in the past stage `m_{a,0}` for all sufficiently negative `a`, when it is a past edge.
* `stage_rightIn_path`, `stage_rightIn_path_top` (S2d): the `i`-th edge of `stRightIn (m_{a,0})` from `x̄₁`
  is the `i`-th edge of the plane rightmost in-path to `x̄₁`, as long as that path stays in the past.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter KState Relation Internal.Section4 Internal.LocalLimit.Ball
  Internal.LocalLimit.Exhaust Internal.Quadrant

/-- The rightmost incoming edge at a vertex interior in a later stage of the same run, if it is an edge of
the earlier stage, is the rightmost incoming edge in the earlier stage. -/
theorem rightIn_restrict {s S : KState} (hs : Good s) (hS : Good S) (hLoc : Loc s S id id)
    (hLR : ∀ e ∈ s.LR, e ∈ S.LR) {v : ℕ} (hv : IntV S v)
    (H1 : ∀ n, n < 2 * s.E.length → S.vt n = v → S.presentBwd n = true → s.presentBwd n = true)
    {e : ℕ} (he : e < s.E.length) (hep : (s.edge e).missing = false)
    (h : S.rightIn v = some e) : s.rightIn v = some e := by
  have hvt : ∀ d, d < 2 * s.E.length → S.vt d = s.vt d := by
    intro d hd
    have := vt_pD hLoc hd
    rwa [pD_id] at this
  have hElt : ∀ d, d < 2 * s.E.length → d < 2 * S.E.length := by
    intro d hd
    have := hLoc.lt (d / 2) (by omega)
    simp only [id] at this
    omega
  have hpS : ∀ d, d < 2 * s.E.length → s.presentBwd d = true → S.presentBwd d = true := by
    intro d hd hp
    obtain ⟨h1, h2⟩ := (presentBwd_iff hd).1 hp
    exact (presentBwd_iff (hElt d hd)).2 ⟨h1, hLoc.pres _ (by omega) h2⟩
  have core : ∀ x, x < 2 * s.E.length → s.presentBwd x = true → S.vt x = v →
      s.isRightIn x = S.isRightIn x := by
    intro x hx hp hxv
    have hpS' := hpS x hx hp
    obtain ⟨hodd, hpres⟩ := (presentBwd_iff hx).1 hp
    have hnoS : x ∉ S.outerCycle := hv.not_outer hxv
    have hnos : x ∉ s.outerCycle := by
      intro ho
      rcases mem_outerCycle_iff.1 ho with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · omega
      · omega
      · exact hnoS (mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inl ⟨a, hLR a ha, rfl⟩))))
      · have hm := hs.inv.wf.ll a ha
        have e2 : (2 * a + 1) / 2 = a := by omega
        rw [e2, hm] at hpres
        simp at hpres
    have hln : S.leftNb x = s.leftNb x := by
      have := leftNb_transport hs hS hLoc hx hnos
      rw [pD_id] at this
      rw [this]
      cases s.leftNb x with
      | none => rfl
      | some n => simp [pD_id]
    unfold KState.isRightIn
    rw [hp, hpS', hln, decide_eq_false hnos, decide_eq_false hnoS]
    cases hn : s.leftNb x with
    | none => rfl
    | some n =>
      have hr : s.rotIter? 1 x = some n := by simp [KState.rotIter?, hn]
      obtain ⟨hnl, hnv⟩ := rotIter_vt hs 1 x hx n hr
      have hb : s.presentBwd n = S.presentBwd n := by
        apply Bool.eq_iff_iff.2
        constructor
        · exact hpS n hnl
        · exact H1 n hnl (by rw [hvt n hnl, hnv, ← hvt x hx, hxv])
      simp only [hb]
  have hS' : pickE ((S.inDarts v).filter S.isRightIn) = some e := h
  generalize hL : (S.inDarts v).filter S.isRightIn = L at hS'
  rcases L with _ | ⟨dS, _ | ⟨d2, l⟩⟩
  · simp [pickE] at hS'
  · simp only [pickE, Option.some.injEq] at hS'
    have hmemS : dS ∈ (S.inDarts v).filter S.isRightIn := by rw [hL]; simp
    obtain ⟨hin, hri⟩ := List.mem_filter.1 hmemS
    obtain ⟨hlt, hpb, hvd⟩ := mem_inDarts.1 hin
    obtain ⟨hodd, -⟩ := (presentBwd_iff hlt).1 hpb
    have hds : dS < 2 * s.E.length := by omega
    have hps : s.presentBwd dS = true := (presentBwd_iff hds).2 ⟨hodd, by rw [hS']; exact hep⟩
    have hlist : (s.inDarts v).filter s.isRightIn = [dS] := by
      apply List.perm_singleton.1
      rw [List.perm_ext_iff_of_nodup ((inDarts_nodup s v).filter _) (List.nodup_singleton dS)]
      intro x
      simp only [List.mem_filter, mem_inDarts, List.mem_singleton]
      constructor
      · rintro ⟨⟨hx, hp, hxv⟩, hr⟩
        have hxv' : S.vt x = v := by rw [hvt x hx, hxv]
        have hxm : x ∈ (S.inDarts v).filter S.isRightIn := by
          refine List.mem_filter.2 ⟨mem_inDarts.2 ⟨hElt x hx, hpS x hx hp, hxv'⟩, ?_⟩
          rw [← core x hx hp hxv']; exact hr
        rw [hL] at hxm
        simpa using hxm
      · rintro rfl
        refine ⟨⟨hds, hps, by rw [← hvt x hds]; exact hvd⟩, ?_⟩
        rw [core x hds hps hvd]; exact hri
    show pickE ((s.inDarts v).filter s.isRightIn) = some e
    rw [hlist]
    simp [pickE, hS']
  · simp [pickE] at hS'

/-- An edge entering the tail of `λ_t` is older than `λ_t`. -/
theorem glue_head_tail_lt {η : ℤ → Step} (hR : PlaneReg η) {t' t : ℤ}
    (h : Glue η (t', true) (t, false)) : t' < t := by
  have hq : (Quot.mk (Glue η) (t', true) : Vtx η) = Quot.mk (Glue η) (t, false) := Quot.sound h
  have hstep : PStep η (Quot.mk (Glue η) (t', false)) (Quot.mk (Glue η) (t, false)) := ⟨t', rfl, hq⟩
  by_contra hcon
  have hle : t ≤ t' := not_lt.mp hcon
  have hw : (Quot.mk (Glue η) (t, false) : Vtx η) = Quot.mk (Glue η) (t', false) := by
    rcases hle.lt_or_eq with hlt | rfl
    · exact hat_no_past_out hR.osc hR.exh hR.acyc (hR.sub t') hlt rfl le_rfl hq
        (ReflTransGen.single hstep)
    · rfl
  rw [hw] at hstep
  exact hR.acyc _ (TransGen.single hstep)

/-- An old edge that becomes active after the stage is a stub of `UR`. -/
theorem old_future_mem_UR (ζ : ℕ → Step) {K i : ℕ} (hi : K < i)
    (he : lamId ζ i < (stageN ζ K).E.length) : lamId ζ i ∈ (stageN ζ K).UR := by
  have hmiss : ((stageN ζ K).edge (lamId ζ i)).missing = true := by
    by_contra hp
    have hp' : ((stageN ζ K).edge (lamId ζ i)).missing = false := by simpa using hp
    obtain ⟨j, hj, hl⟩ := present_is_lam ζ K _ he hp'
    have := lamId_inj _ hl
    omega
  rcases (good_stageN ζ K).geo.miss _ he hmiss with hu | hl
  · exact hu
  · exact absurd rfl (ll_not_lam ζ K _ hl i)

/-- The rightmost incoming edge of a plane vertex, read in the past stage: the core, with the hypothesis
`hH` that no stub of the past stage enters the vertex. -/
theorem stage_rightIn_core {η : ℤ → Step} (hV : VertexExh η) {j : ℤ} {σ : Bool} {t : ℤ}
    (h : rightInPlane η j σ = some t) (ht0 : t ≤ 0)
    (hH : ∀ᶠ a in atBot, ∀ i : ℕ, (-a).toNat < i →
      lamId (shiftSeq η a) i < (stage η a (-a).toNat).E.length →
      endId (shiftSeq η a) i true ≠ endId (shiftSeq η a) (j - a).toNat σ) :
    ∀ᶠ a in atBot, (stage η a (-a).toNat).rightIn (endId (shiftSeq η a) (j - a).toNat σ) =
      some (lamId (shiftSeq η a) (t - a).toNat) := by
  obtain ⟨A, B, hAB⟩ := exists_int_point hV j σ
  have h' := h
  unfold rightInPlane planeLim at h'
  have h1 := evLimBot_some_ev h'
  filter_upwards [h1, eventually_le_atBot A, eventually_le_atBot j, eventually_le_atBot t, hH]
    with a ha haA haj hat hHa
  rw [if_pos haj] at ha
  obtain ⟨k, hk, hkB, hkK, hkj⟩ := ((evLim_some_ev ha).and ((eventually_ge_atTop (B - a).toNat).and
    ((eventually_ge_atTop (-a).toNat).and (eventually_ge_atTop (j - a).toNat)))).exists
  obtain ⟨e, he, hi⟩ := Option.bind_eq_some_iff.mp hk
  cases hc : edgeTime (shiftSeq η a) k e with
  | none => simp [hc] at hi
  | some i =>
    simp only [hc] at hi
    have hti : a + (i : ℤ) = t := by simpa using hi
    obtain ⟨hik, hlam⟩ := edgeTime_some (shiftSeq η a) hc
    have hi' : (t - a).toNat = i := by omega
    rw [hi', hlam]
    have hiK : i ≤ (-a).toNat := by omega
    have helt : e < (stage η a (-a).toNat).E.length := by
      rw [← hlam]; exact lamId_lt_ext _ hiK
    have hep : ((stage η a (-a).toNat).edge e).missing = false := by
      rw [← hlam]
      exact stageN_present (shiftSeq η a) hiK (lamId_lt _ _) (lamId_present _ _)
    refine rightIn_restrict (good_stage η a _) (good_stage η a k) (loc_stageN_ext (shiftSeq η a) hkK)
      (fun e' he' => (lemma_2_7_mono η a hkK).2.subset he') (hAB a k haA (by omega)) ?_ helt hep he
    intro n hn hnv hnp
    have hnS : n < 2 * (stage η a k).E.length := by
      have := stageN_E_mono (shiftSeq η a) hkK
      change n < 2 * (stageN (shiftSeq η a) (-a).toNat).E.length at hn
      change n < 2 * (stageN (shiftSeq η a) k).E.length
      omega
    obtain ⟨hodd, hpres⟩ := (presentBwd_iff hnS).1 hnp
    obtain ⟨i', hi'k, hl'⟩ := present_is_lam (shiftSeq η a) k (n / 2)
      (by change n < 2 * (stageN (shiftSeq η a) k).E.length at hnS; omega) hpres
    by_cases hc' : i' ≤ (-a).toNat
    · refine (presentBwd_iff hn).2 ⟨hodd, ?_⟩
      rw [← hl']
      exact stageN_present (shiftSeq η a) hc' (lamId_lt _ _) (lamId_present _ _)
    · exfalso
      refine hHa i' (by omega) ?_ ?_
      · rw [hl']
        change n < 2 * (stageN (shiftSeq η a) (-a).toNat).E.length at hn
        change n / 2 < (stageN (shiftSeq η a) (-a).toNat).E.length
        omega
      · have hvn : (stage η a k).vt n = ((stage η a k).edge (n / 2)).head := by
          unfold KState.vt
          simp [hodd]
        have hend := endId_eq_edge_ends (shiftSeq η a) hi'k true
        rw [if_pos rfl, hl'] at hend
        rw [hend, ← hnv, hvn]
        rfl

/-- The rightmost incoming edge at the tail of a past edge, read in the past stage. -/
theorem stage_rightIn_tail {η : ℤ → Step} (hR : PlaneReg η) {tj t : ℤ} (htj : tj ≤ 0)
    (h : rightInPlane η tj false = some t) (ht0 : t ≤ 0) :
    ∀ᶠ a in atBot, (stage η a (-a).toNat).rightIn (endId (shiftSeq η a) (tj - a).toNat false) =
      some (lamId (shiftSeq η a) (t - a).toNat) := by
  refine stage_rightIn_core hR.exh h ht0 ?_
  filter_upwards [eventually_le_atBot tj] with a ha i hi _ heq
  have hg : Glue η (a + (i : ℤ), true) (tj, false) := by
    refine ⟨a, le_min (by simp) ha, ?_⟩
    show endId (shiftSeq η a) (a + (i : ℤ) - a).toNat true = endId (shiftSeq η a) (tj - a).toNat false
    have e1 : (a + (i : ℤ) - a).toNat = i := by omega
    rw [e1]; exact heq
  have := glue_head_tail_lt hR hg
  omega

/-- The rightmost incoming edge at `x̄₁ = λ_0^+`, read in the past stage. -/
theorem stage_rightIn_top {η : ℤ → Step} (hR : PlaneReg η) {t : ℤ}
    (h : rightInPlane η 0 true = some t) (ht0 : t ≤ 0) :
    ∀ᶠ a in atBot, (stage η a (-a).toNat).rightIn (endId (shiftSeq η a) (0 - a).toNat true) =
      some (lamId (shiftSeq η a) (t - a).toNat) := by
  refine stage_rightIn_core hR.exh h ht0 ?_
  filter_upwards [eventually_le_atBot (0 : ℤ)] with a ha i hi he heq
  have hu := old_future_mem_UR (shiftSeq η a) hi he
  have hur : a + (i : ℤ) ∈ urTimes η a (-a).toNat := by
    refine ⟨_, hu, evLim_of_eventually _ _ (eventually_atTop.2 ⟨i, fun k' hk' => ?_⟩)⟩
    exact planeEdgeTime_lamId η a hk'
  have hU := bdy_U3 η hR.osc 0
  have hmem : a + (i : ℤ) ∈ {t | ∃ a ≤ 0, t ∈ urTimes η a (0 - a).toNat} :=
    ⟨a, ha, by rwa [zero_sub]⟩
  rw [hU] at hmem
  obtain ⟨p, hp⟩ := hmem
  obtain ⟨hreach, -⟩ := rightPath_reach ((p : ℕ) - 1) (0, true) (a + (i : ℤ)) hp
  have hq : (Quot.mk (Glue η) (a + (i : ℤ), true) : Vtx η) = Quot.mk (Glue η) (0, true) := by
    refine Quot.sound ⟨a, le_min (by simp) ha, ?_⟩
    show endId (shiftSeq η a) (a + (i : ℤ) - a).toNat true = endId (shiftSeq η a) (0 - a).toNat true
    have e1 : (a + (i : ℤ) - a).toNat = i := by omega
    rw [e1]; exact heq
  exact hR.acyc _ (TransGen.tail' hreach ⟨a + (i : ℤ), rfl, hq⟩)

/-- **S2d** for one sequence: the stage path follows the plane rightmost in-path, as long as the plane path
stays in the past. -/
theorem stage_rightIn_path {η : ℤ → Step} (hR : PlaneReg η) :
    ∀ (i : ℕ) (p : ℤ × Bool) (t : ℤ), (p = (0, true) ∨ (p.2 = false ∧ p.1 ≤ 0)) →
      (∀ i' t', rightInPathPlane η i' p = some t' → t' ≤ 0 ∧ ∃ g, g ≤ 0 ∧ faceRightOf η t' = some g) →
      rightInPathPlane η i p = some t →
      ∀ᶠ a in atBot, ∀ n, i < n →
        (stRightIn (stage η a (-a).toNat) n (endId (shiftSeq η a) (p.1 - a).toNat p.2))[i]? =
          some (lamId (shiftSeq η a) (t - a).toNat) := by
  have hvtx : ∀ (p : ℤ × Bool) (t : ℤ), (p = (0, true) ∨ (p.2 = false ∧ p.1 ≤ 0)) →
      rightInPlane η p.1 p.2 = some t → (t ≤ 0 ∧ ∃ g, g ≤ 0 ∧ faceRightOf η t = some g) →
      ∀ᶠ a in atBot, stSel (stage η a (-a).toNat) (endId (shiftSeq η a) (p.1 - a).toNat p.2) =
        some (lamId (shiftSeq η a) (t - a).toNat) := by
    rintro ⟨j, σ⟩ t hp h ⟨ht, g, hg0, hg⟩
    have hr : ∀ᶠ a in atBot, (stage η a (-a).toNat).rightIn
        (endId (shiftSeq η a) (j - a).toNat σ) = some (lamId (shiftSeq η a) (t - a).toNat) := by
      rcases hp with hp | ⟨hp1, hp2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact stage_rightIn_top hR h ht
      · simp only at hp1 hp2
        subst hp1
        exact stage_rightIn_tail hR hp2 h ht
    filter_upwards [hr, stage_face_of_plane hg0 hg] with a h1 h2
    refine stSel_of_rightIn h1 ?_
    have h2' : faceIdOfDart (stage η a (-a).toNat) (2 * lamId (shiftSeq η a) (t - a).toNat + 1) =
        some (lamId (shiftSeq η a) (g - a).toNat) := by simpa using h2
    rw [h2']; rfl
  intro i
  induction i with
  | zero =>
    intro p t hp hle h
    filter_upwards [hvtx p t hp h (hle 0 t h)] with a ha n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [stRightIn, ha]
  | succ i ih =>
    intro p t hp hle h
    obtain ⟨t0, h0, h1⟩ := Option.bind_eq_some_iff.mp h
    have ht0 : t0 ≤ 0 := (hle 0 t0 h0).1
    have hle' : ∀ i' t', rightInPathPlane η i' (t0, false) = some t' →
        t' ≤ 0 ∧ ∃ g, g ≤ 0 ∧ faceRightOf η t' = some g := by
      intro i' t' h'
      refine hle (i' + 1) t' ?_
      show (rightInPlane η p.1 p.2).bind _ = some t'
      rw [h0]; exact h'
    filter_upwards [hvtx p t0 hp h0 (hle 0 t0 h0), ih (t0, false) t (Or.inr ⟨rfl, ht0⟩) hle' h1,
      eventually_le_atBot t0] with a ha hih hat0 n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have htail : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) (t0 - a).toNat)).tail =
        endId (shiftSeq η a) (t0 - a).toNat false := by
      rw [endId_eq_edge_ends (shiftSeq η a) (show (t0 - a).toNat ≤ (-a).toNat by omega) false]
      simp
      rfl
    simp only [stRightIn, ha, List.getElem?_cons_succ]
    rw [htail]
    exact hih m (by omega)

/-- The past stage has more than `K` edges. -/
theorem stage_E_length_gt (ζ : ℕ → Step) (K : ℕ) : K < (stageN ζ K).E.length := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (K + 1))
    (t := Finset.range (stageN ζ K).E.length) (lamId ζ)
    (fun i hi => by
      have hi' : i ≤ K := by
        have := Finset.mem_range.1 (Finset.mem_coe.1 hi); omega
      exact Finset.mem_coe.2 (Finset.mem_range.2 (lamId_lt_ext ζ hi')))
    (fun i _ j _ h => lamId_inj ζ h)
  simp only [Finset.card_range] at h
  omega

/-- **S2d** for one sequence, from the vertex `x̄₁` and with the fuel of `stP`. -/
theorem stage_rightIn_path_top {η : ℤ → Step} (hR : PlaneReg η)
    (hle : ∀ i t, rightInPathPlane η i (0, true) = some t →
      t ≤ 0 ∧ ∃ g, g ≤ 0 ∧ faceRightOf η t = some g) {i : ℕ} {t : ℤ}
    (h : rightInPathPlane η i (0, true) = some t) :
    ∀ᶠ a in atBot,
      (stRightIn (stage η a (-a).toNat) (stage η a (-a).toNat).E.length
        ((stage η a (-a).toNat).edge (stage η a (-a).toNat).active).head)[i]? =
        some (lamId (shiftSeq η a) (t - a).toNat) := by
  filter_upwards [stage_rightIn_path hR i (0, true) t (Or.inl rfl) hle h,
    eventually_le_atBot (-(i : ℤ))] with a ha hai
  have hlen := stage_E_length_gt (shiftSeq η a) (-a).toNat
  have := ha (stage η a (-a).toNat).E.length
    (by change i < (stageN (shiftSeq η a) (-a).toNat).E.length; omega)
  have e0 : (0 - a).toNat = (-a).toNat := by rw [zero_sub]
  simp only [e0] at this
  exact this

end BipolarBusemann

end
