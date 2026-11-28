module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasRegionSound
public import BipolarBusemann.Internal.Quadrant.BeadFaceSet
public import BipolarBusemann.Internal.Quadrant.BeadFaceShape
public import BipolarBusemann.Internal.Boundary.Straddle
public import BipolarBusemann.Internal.Boundary.BetaR3

/-!
# HREG-S2, part 9: the region certificate (S2f), soundness half

For every start `a ≤ 0`, with `s = m_{a,0}`:

* `stSel_complete`: if the plane rightmost incoming edge `λ_{t₀}` of a path vertex has `a ≤ t₀ ≤ 0` and its right
  face has index `> a`, the stage selector returns it (the dart is off the outer cycle because an edge of the
  lower-right boundary of `m_{a,0}` has a right face of index `≤ a`, `straddle_iff`).
* `stRightIn_plane`: every edge of the stage path is the plane path edge of the same position.
* `stRightIn_complete`: the stage path contains the plane path edge of position `i` when the first `i + 1`
  plane path edges have time `≥ a` and right faces of index `> a`.
* `rightInPath_prefix_mono`: times and right-face indices decrease along the plane rightmost in-path.
* `stage_stD_sound`: a past edge of `stD (m_{a,0})` is in the plane region.  A chain of recorded faces of
  `m_{a,0}` from a seed of the stage path is a plane chain of faces on the right of `P`: its crossing edges are
  off `P`, since a present edge of `P` with a recorded right face is on the stage path.
* `ae_stage_region_sound`: the soundness half of S2f for `η = Ψ ξ`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter KState Relation Internal.Section4 Internal.LocalLimit.Ball
  Internal.LocalLimit.Exhaust Internal.Quadrant

/-- The plane path `P_η` read from `x̄₁`: the rightmost in-path to `x̄₁` and `β̄_0^R`. -/
def stPlaneP (η : ℤ → Step) : Set ℤ :=
  {t | ∃ i, rightInPathPlane η i (0, true) = some t} ∪ {t | ∃ k : ℕ+, betaR η 0 k = some t}

/-- The stage selector returns the plane rightmost incoming edge when it is present with a recorded right
face. -/
theorem stSel_complete {η : ℤ → Step} (hR : PlaneReg η) {a : ℤ} (ha : a ≤ 0) {p : ℤ × Bool}
    (hp : p = (0, true) ∨ (p.2 = false ∧ a ≤ p.1 ∧ p.1 ≤ 0)) {t0 g0 : ℤ}
    (h : rightInPlane η p.1 p.2 = some t0) (hat : a ≤ t0) (ht0 : t0 ≤ 0)
    (hg : faceRightOf η t0 = some g0) (hag : a < g0) :
    stSel (stage η a (-a).toNat) (endId (shiftSeq η a) (p.1 - a).toNat p.2) =
      some (lamId (shiftSeq η a) (t0 - a).toNat) := by
  have hs := good_stage η a (-a).toNat
  have hpa : a ≤ p.1 ∧ p.1 ≤ 0 := by
    rcases hp with rfl | ⟨-, h1, h2⟩
    · exact ⟨ha, le_rfl⟩
    · exact ⟨h1, h2⟩
  have hi1 : (t0 - a).toNat ≤ (-a).toNat := by omega
  have hel : lamId (shiftSeq η a) (t0 - a).toNat < (stage η a (-a).toNat).E.length :=
    lamId_lt_ext _ hi1
  have hep : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) (t0 - a).toNat)).missing = false :=
    stageN_present (shiftSeq η a) hi1 (lamId_lt _ _) (lamId_present _ _)
  have hglue : Glue η (t0, true) p := (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 (rightInPlane_vtx h)
  have heh : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) (t0 - a).toNat)).head =
      endId (shiftSeq η a) (p.1 - a).toNat p.2 := by
    rw [← endId_eq_of_glue (p := (t0, true)) hat hpa.1 hglue]
    exact edge_head_lamId (shiftSeq η a) hi1
  have hd : 2 * lamId (shiftSeq η a) (t0 - a).toNat + 1 < 2 * (stage η a (-a).toNat).E.length := by
    omega
  have e2 : (2 * lamId (shiftSeq η a) (t0 - a).toNat + 1) / 2 = lamId (shiftSeq η a) (t0 - a).toNat := by
    omega
  have htime : planeEdgeTime η a (-a).toNat (lamId (shiftSeq η a) (t0 - a).toNat) = some t0 := by
    rw [planeEdgeTime_lamId η a hi1]
    congr 1
    omega
  -- the dart is off the outer cycle
  have hno : 2 * lamId (shiftSeq η a) (t0 - a).toNat + 1 ∉ (stage η a (-a).toNat).outerCycle := by
    intro ho
    rcases mem_outerCycle_iff.1 ho with ⟨x, _, hx⟩ | ⟨x, _, hx⟩ | ⟨x, hxm, hx⟩ | ⟨x, hxm, hx⟩
    · omega
    · omega
    · have hxe : x = lamId (shiftSeq η a) (t0 - a).toNat := by omega
      subst hxe
      have hlr : t0 ∈ {t | ∃ j : ℕ, t ∈ lrTimes η a j} := ⟨(-a).toNat, _, hxm, htime⟩
      rw [bdy_R3 η hR.osc a] at hlr
      have hpt : t0 ∈ pathTimes η a := by
        rw [pathTimes_eq_union]
        rcases hlr with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      obtain ⟨jL, jR, hL, hRt⟩ := faces_of_exh hR.osc t0
      have := ((straddle_iff hR.osc a t0 jL jR hL hRt).2 hpt).1
      rw [hg] at hRt
      have := Option.some.inj hRt
      omega
    · have hxe : x = lamId (shiftSeq η a) (t0 - a).toNat := by omega
      subst hxe
      have hm := hs.inv.wf.ll _ hxm
      rw [hep] at hm
      simp at hm
  -- its right face is recorded
  have hface : (faceIdOfDart (stage η a (-a).toNat)
      (2 * lamId (shiftSeq η a) (t0 - a).toNat + 1)).isSome = true := by
    obtain ⟨rl, hrl, hdrl⟩ := exists_face_of_not_outer hs hd hno
    obtain ⟨i, -, hF⟩ := faces_time (shiftSeq η a) (-a).toNat rl hrl
    rw [faceIdOfDart_of_face hs (facesShape_stageN (shiftSeq η a) (-a).toNat) hrl hdrl hF.2.2.1]
    rfl
  have hpbs : (stage η a (-a).toNat).presentBwd (2 * lamId (shiftSeq η a) (t0 - a).toNat + 1) = true :=
    (presentBwd_iff hd).2 ⟨by omega, by rw [e2]; exact hep⟩
  have hvd : (stage η a (-a).toNat).vt (2 * lamId (shiftSeq η a) (t0 - a).toNat + 1) =
      endId (shiftSeq η a) (p.1 - a).toNat p.2 := by
    rw [vt_bwd]; exact heh
  -- it is rightmost: transport to a large stage
  have hri : (stage η a (-a).toNat).isRightIn (2 * lamId (shiftSeq η a) (t0 - a).toNat + 1) = true := by
    obtain ⟨A, B, hAB⟩ := exists_int_point hR.exh p.1 p.2
    have h' := h
    unfold rightInPlane planeLim at h'
    have h1 := evLimBot_some_ev h'
    obtain ⟨a', ha1, haa, haA⟩ := (h1.and ((eventually_le_atBot a).and (eventually_le_atBot A))).exists
    rw [if_pos (show a' ≤ p.1 by omega)] at ha1
    obtain ⟨k', hk1, hk2, hk3⟩ := ((evLim_some_ev ha1).and ((eventually_ge_atTop
      ((a + (((-a).toNat : ℕ) : ℤ) - a').toNat)).and (eventually_ge_atTop (B - a').toNat))).exists
    obtain ⟨e', he', hi⟩ := Option.bind_eq_some_iff.mp hk1
    cases hc : edgeTime (shiftSeq η a') k' e' with
    | none => simp [hc] at hi
    | some i' =>
      simp only [hc] at hi
      have hti : a' + (i' : ℤ) = t0 := by simpa using hi
      obtain ⟨hik, hlam'⟩ := edgeTime_some (shiftSeq η a') hc
      obtain ⟨π, ψ, hL, hinj, hlam, hend⟩ := exists_loc_embed_end η haa
        (show a + (((-a).toNat : ℕ) : ℤ) ≤ a' + (k' : ℤ) by omega)
      have hS := good_stage η a' k'
      have hψ : endId (shiftSeq η a') (p.1 - a').toNat p.2 =
          ψ (endId (shiftSeq η a) (p.1 - a).toNat p.2) := by
        have := hend (p.1 - a).toNat (by omega) p.2
        have e3 : (p.1 - a').toNat = (a - a').toNat + (p.1 - a).toNat := by omega
        rw [e3]; exact this
      have hint : IntV (stage η a' k') (ψ (endId (shiftSeq η a) (p.1 - a).toNat p.2)) := by
        rw [← hψ]; exact hAB a' k' haA (by omega)
      rw [hψ] at he'
      have he'' : pickE (((stage η a' k').inDarts (ψ (endId (shiftSeq η a) (p.1 - a).toNat p.2))).filter
          (stage η a' k').isRightIn) = some e' := he'
      generalize hLs : ((stage η a' k').inDarts (ψ (endId (shiftSeq η a) (p.1 - a).toNat p.2))).filter
          (stage η a' k').isRightIn = L at he''
      rcases L with _ | ⟨dS, _ | ⟨d2, l⟩⟩
      · simp [pickE] at he''
      · simp only [pickE, Option.some.injEq] at he''
        have hmemS : dS ∈ ((stage η a' k').inDarts
            (ψ (endId (shiftSeq η a) (p.1 - a).toNat p.2))).filter (stage η a' k').isRightIn := by
          rw [hLs]; simp
        obtain ⟨hin, hriS⟩ := List.mem_filter.1 hmemS
        obtain ⟨hltS, hpbS, hvS⟩ := mem_inDarts.1 hin
        obtain ⟨hoddS, -⟩ := (presentBwd_iff hltS).1 hpbS
        have hπ : π (lamId (shiftSeq η a) (t0 - a).toNat) = e' := by
          rw [hlam _ hi1, ← hlam']
          congr 1
          omega
        have hdS : pD π (2 * lamId (shiftSeq η a) (t0 - a).toNat + 1) = dS := by
          rw [pD_bwd, hπ]; omega
        have hnoS : dS ∉ (stage η a' k').outerCycle := hint.not_outer hvS
        have hln := leftNb_transport hs hS hL hd hno
        rw [hdS] at hln
        have hrot := leftNb_eq_rot hs ⟨_, hd⟩
        simp only at hrot
        set n := ((kmapCM (stage η a (-a).toNat) hs).rot
          ⟨2 * lamId (shiftSeq η a) (t0 - a).toNat + 1, hd⟩).1 with hn
        have hnl : n < 2 * (stage η a (-a).toNat).E.length :=
          ((kmapCM (stage η a (-a).toNat) hs).rot
            ⟨2 * lamId (shiftSeq η a) (t0 - a).toNat + 1, hd⟩).2
        rw [hrot] at hln
        simp only [Option.map_some] at hln
        unfold KState.isRightIn at hriS ⊢
        rw [hpbS, decide_eq_false hnoS, hln] at hriS
        rw [hpbs, decide_eq_false hno, hrot]
        simp only [Bool.true_and, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
          Bool.not_eq_eq_eq_not, Bool.not_true] at hriS ⊢
        by_cases hpn : (stage η a (-a).toNat).presentBwd n = true
        · left
          obtain ⟨hnodd, hnpres⟩ := (presentBwd_iff hnl).1 hpn
          have hpS' : (stage η a' k').presentBwd (pD π n) = true := by
            rw [presentBwd_pD hL hnl hnpres]; exact hpn
          rcases hriS with heq | hfalse
          · rw [← hdS] at heq
            have h4 := congrArg (· / 2) heq
            simp only [pD_div, e2] at h4
            have h5 := hinj _ _ (by omega) hel hnpres hep h4
            omega
          · rw [hpS'] at hfalse
            simp at hfalse
        · right
          simpa using hpn
      · simp [pickE] at he''
  -- uniqueness
  unfold stSel
  have hlist : ((((stage η a (-a).toNat).inDarts (endId (shiftSeq η a) (p.1 - a).toNat p.2)).filter
      (stage η a (-a).toNat).isRightIn).filter
      fun d => (faceIdOfDart (stage η a (-a).toNat) d).isSome) =
      [2 * lamId (shiftSeq η a) (t0 - a).toNat + 1] := by
    apply List.perm_singleton.1
    rw [List.perm_ext_iff_of_nodup (((inDarts_nodup _ _).filter _).filter _) (List.nodup_singleton _)]
    intro x
    simp only [List.mem_filter, mem_inDarts, List.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hx, hpx, hxv⟩, hrx⟩, hfx⟩
      obtain ⟨hxodd, hxpres⟩ := (presentBwd_iff hx).1 hpx
      have ex : 2 * (x / 2) + 1 = x := by omega
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hfx
      obtain ⟨rl, hrl, hdx, -⟩ := faceIdOfDart_spec hf
      have hnox := outer_disjoint_face hs hrl hdx
      have hxh : ((stage η a (-a).toNat).edge (x / 2)).head =
          endId (shiftSeq η a) (p.1 - a).toNat p.2 := by
        rw [← hxv]
        unfold KState.vt
        simp [hxodd]
      have e0 : a + (((p.1 - a).toNat : ℕ) : ℤ) = p.1 := by omega
      have := (stage_isRightIn_plane (show (p.1 - a).toNat ≤ (-a).toNat by omega)
        (show x / 2 < (stage η a (-a).toNat).E.length by omega) hxpres hxh (by rw [ex]; exact hrx)
        (by rw [ex]; exact hnox)
        (fun n hn hnv hodd => no_missing_in hR ha hp hel hep heh hn hnv hodd)
        (by rw [e0]; exact h)).2
      omega
    · rintro rfl
      exact ⟨⟨⟨hd, hpbs, hvd⟩, hri⟩, hface⟩
  rw [hlist]
  simp only [pickE, e2]

theorem rightInPath_succ_left {η : ℤ → Step} {p : ℤ × Bool} {t0 : ℤ}
    (h0 : rightInPlane η p.1 p.2 = some t0) (i : ℕ) :
    rightInPathPlane η (i + 1) p = rightInPathPlane η i (t0, false) := by
  show (rightInPlane η p.1 p.2).bind _ = _
  rw [h0]; rfl

/-- Every edge of the stage path is the plane path edge of the same position. -/
theorem stRightIn_plane {η : ℤ → Step} (hR : PlaneReg η) {a : ℤ} (ha : a ≤ 0) :
    ∀ (j n : ℕ) (p : ℤ × Bool), (p = (0, true) ∨ (p.2 = false ∧ a ≤ p.1 ∧ p.1 ≤ 0)) →
      (∀ i t, rightInPathPlane η i p = some t → t ≤ 0) →
      (∀ i, ∃ t, rightInPathPlane η i p = some t) → ∀ e,
      (stRightIn (stage η a (-a).toNat) n (endId (shiftSeq η a) (p.1 - a).toNat p.2))[j]? = some e →
      ∃ t, rightInPathPlane η j p = some t ∧ a ≤ t ∧ e = lamId (shiftSeq η a) (t - a).toNat := by
  intro j
  induction j with
  | zero =>
    intro n p hp hle hex e h
    cases n with
    | zero => simp [stRightIn] at h
    | succ m =>
      cases hr : stSel (stage η a (-a).toNat) (endId (shiftSeq η a) (p.1 - a).toNat p.2) with
      | none => simp [stRightIn, hr] at h
      | some e0 =>
        simp only [stRightIn, hr, List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        obtain ⟨t, ht⟩ := hex 0
        exact ⟨t, ht, stSel_plane hR ha hp hr ht⟩
  | succ j ih =>
    intro n p hp hle hex e h
    cases n with
    | zero => simp [stRightIn] at h
    | succ m =>
      cases hr : stSel (stage η a (-a).toNat) (endId (shiftSeq η a) (p.1 - a).toNat p.2) with
      | none => simp [stRightIn, hr] at h
      | some e0 =>
        simp only [stRightIn, hr, List.getElem?_cons_succ] at h
        obtain ⟨t0, ht0⟩ := hex 0
        have ht0' : rightInPlane η p.1 p.2 = some t0 := ht0
        obtain ⟨hat0, he0⟩ := stSel_plane hR ha hp hr ht0'
        subst he0
        have ht0le := hle 0 t0 ht0
        have htail : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) (t0 - a).toNat)).tail =
            endId (shiftSeq η a) (t0 - a).toNat false :=
          edge_tail_lamId (shiftSeq η a) (show (t0 - a).toNat ≤ (-a).toNat by omega)
        rw [htail] at h
        obtain ⟨t, ht, hat, he⟩ := ih m (t0, false) (Or.inr ⟨rfl, hat0, ht0le⟩)
          (fun i t h' => hle (i + 1) t (by rw [rightInPath_succ_left ht0']; exact h'))
          (fun i => by
            obtain ⟨t, ht⟩ := hex (i + 1)
            exact ⟨t, by rw [← rightInPath_succ_left ht0']; exact ht⟩) e h
        exact ⟨t, by rw [rightInPath_succ_left ht0']; exact ht, hat, he⟩

/-- The stage path contains the plane path edge of position `i` when the plane path edges up to `i` are
present with recorded right faces. -/
theorem stRightIn_complete {η : ℤ → Step} (hR : PlaneReg η) {a : ℤ} (ha : a ≤ 0) :
    ∀ (i n : ℕ) (p : ℤ × Bool), (p = (0, true) ∨ (p.2 = false ∧ a ≤ p.1 ∧ p.1 ≤ 0)) →
      (∀ i' ≤ i, ∀ t', rightInPathPlane η i' p = some t' →
        a ≤ t' ∧ t' ≤ 0 ∧ ∃ g, faceRightOf η t' = some g ∧ a < g) → ∀ t,
      rightInPathPlane η i p = some t → i < n →
      (stRightIn (stage η a (-a).toNat) n (endId (shiftSeq η a) (p.1 - a).toNat p.2))[i]? =
        some (lamId (shiftSeq η a) (t - a).toNat) := by
  intro i
  induction i with
  | zero =>
    intro n p hp hpre t h hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hat, ht0, g, hg, hag⟩ := hpre 0 le_rfl t h
    have := stSel_complete hR ha hp h hat ht0 hg hag
    simp [stRightIn, this]
  | succ i ih =>
    intro n p hp hpre t h hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t0, h0, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hat, ht0, g, hg, hag⟩ := hpre 0 (Nat.zero_le _) t0 h0
    have hsel := stSel_complete hR ha hp h0 hat ht0 hg hag
    simp only [stRightIn, hsel, List.getElem?_cons_succ]
    have htail : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) (t0 - a).toNat)).tail =
        endId (shiftSeq η a) (t0 - a).toNat false :=
      edge_tail_lamId (shiftSeq η a) (show (t0 - a).toNat ≤ (-a).toNat by omega)
    rw [htail]
    exact ih m (t0, false) (Or.inr ⟨rfl, hat, ht0⟩)
      (fun i' hi' t' h' => hpre (i' + 1) (by omega) t' (by rw [rightInPath_succ_left h0]; exact h'))
      t h1 (by omega)

/-- Times and right-face indices decrease along the plane rightmost in-path. -/
theorem rightInPath_prefix_mono {η : ℤ → Step} (hR : PlaneReg η) {q : ℤ × Bool} {i' : ℕ} {t' : ℤ}
    (h' : rightInPathPlane η i' q = some t') :
    ∀ i, i' ≤ i → ∀ t, rightInPathPlane η i q = some t →
      t ≤ t' ∧ ∀ g g', faceRightOf η t = some g → faceRightOf η t' = some g' → g ≤ g' := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro t h
    rw [h'] at h
    obtain rfl := Option.some.inj h
    refine ⟨le_rfl, fun g g' hg hg' => ?_⟩
    rw [hg] at hg'
    exact (Option.some.inj hg').le
  | succ i hi ih =>
    intro t h
    obtain ⟨p0, hp0, hq⟩ := rightInPath_head i q t h
    obtain ⟨h1, h2⟩ := ih p0 hp0
    have hlt := glue_head_tail_lt hR ((MirrorPlaneIso.quot_eq_iff_glue η _ _).1 hq)
    refine ⟨by omega, fun g g' hg hg' => ?_⟩
    have hr : rightInPlane η p0 false = some t := by
      rw [← rightInPath_succ_right i q p0 hp0]; exact h
    obtain ⟨c, hc⟩ := rightOutPlane_isSome hR.osc hR.exh p0 false
    have hb := ring_bottom hR.osc hR.exh hc hr
    obtain ⟨f, g0, hf, hg0, hle⟩ := ring_out_face_mono hR.osc hR.exh hc (t := p0) rfl
    rw [hb, hf] at hg
    obtain rfl := Option.some.inj hg
    exact hle.trans (h2 g0 g' hg0 hg')

/-- **S2f, soundness** for one sequence and every start `a ≤ 0`. -/
theorem stage_stD_sound {η : ℤ → Step} (hR : PlaneReg η)
    (hex : ∀ i, ∃ t, rightInPathPlane η i (0, true) = some t)
    (hle : ∀ i t, rightInPathPlane η i (0, true) = some t → t ≤ 0) {a : ℤ} (ha : a ≤ 0) {t : ℤ}
    (hat : a ≤ t) (ht : t ≤ 0)
    (hmem : lamId (shiftSeq η a) (t - a).toNat ∈ stD (stage η a (-a).toNat)) :
    t ∈ stPlaneP η ∨ ∃ j ∈ RightFacesPlane η (stPlaneP η),
      faceLeftOf η t = some j ∨ faceRightOf η t = some j := by
  have hs := good_stage η a (-a).toNat
  have hv0 : ((stage η a (-a).toNat).edge (stage η a (-a).toNat).active).head =
      endId (shiftSeq η a) (((0 : ℤ), true).1 - a).toNat ((0 : ℤ), true).2 := by
    show _ = endId (shiftSeq η a) (0 - a).toNat true
    rw [zero_sub]; rfl
  -- the edges of the stage path are plane path edges
  have hstP : ∀ e ∈ stP (stage η a (-a).toNat), ∃ t' ∈ stPlaneP η, a ≤ t' ∧
      e = lamId (shiftSeq η a) (t' - a).toNat := by
    rintro e (he | he)
    · obtain ⟨idx, hidx⟩ := List.getElem?_of_mem he
      rw [hv0] at hidx
      obtain ⟨t', ht', hat', rfl⟩ := stRightIn_plane hR ha idx _ (0, true) (Or.inl rfl) hle hex e hidx
      exact ⟨t', Or.inl ⟨idx, ht'⟩, hat', rfl⟩
    · have he0 : e ∈ (stage η a (0 - a).toNat).UR := by rwa [zero_sub]
      obtain ⟨t', ht'⟩ := bdy_E1 η hR.osc 0 a ha e he0
      obtain ⟨hat', hlam⟩ := lamId_of_evLim_planeEdgeTime ht'
      have hur : t' ∈ {t | ∃ a ≤ 0, t ∈ urTimes η a (0 - a).toNat} := ⟨a, ha, e, he0, ht'⟩
      rw [bdy_U3 η hR.osc 0] at hur
      exact ⟨t', Or.inr hur, hat', hlam.symm⟩
  -- a present plane path edge with a recorded right face is on the stage path
  have hPconv : ∀ tc, a ≤ tc → tc ≤ 0 → tc ∈ stPlaneP η → (∃ g, faceRightOf η tc = some g ∧ a < g) →
      lamId (shiftSeq η a) (tc - a).toNat ∈ stP (stage η a (-a).toNat) := by
    rintro tc hatc htc0 (⟨i, hi⟩ | ⟨k, hk⟩) ⟨g, hg, hag⟩
    · have hpre : ∀ i' ≤ i, ∀ t', rightInPathPlane η i' (0, true) = some t' →
          a ≤ t' ∧ t' ≤ 0 ∧ ∃ g', faceRightOf η t' = some g' ∧ a < g' := by
        intro i' hi' t' ht'
        obtain ⟨h1, h2⟩ := rightInPath_prefix_mono hR ht' i hi' tc hi
        obtain ⟨g', hg'⟩ := faceRightOf_exists hR.exh t'
        exact ⟨by omega, hle i' t' ht', g', hg', by have := h2 g g' hg hg'; omega⟩
      have hneg := rightInPath_le_neg hR (hle 0) i tc hi
      have hlen := stage_E_length_gt (shiftSeq η a) (-a).toNat
      have := stRightIn_complete hR ha i (stage η a (-a).toNat).E.length (0, true) (Or.inl rfl) hpre
        tc hi (by change i < (stageN (shiftSeq η a) (-a).toNat).E.length; omega)
      rw [← hv0] at this
      exact Or.inl (List.mem_of_getElem? this)
    · have := (hR.sub 0).2.2.2.2.2 k tc hk
      omega
  -- the recorded faces on the right of the stage path are plane faces on the right of `P`
  have hK : ∀ f ∈ stRightFaces (stage η a (-a).toNat) (stP (stage η a (-a).toNat)),
      ∃ j, j ∈ RightFacesPlane η (stPlaneP η) ∧ a < j ∧ f = lamId (shiftSeq η a) (j - a).toNat := by
    rintro f ⟨e0, he0, f0, hf0, hchain⟩
    obtain ⟨t', ht'P, hat', rfl⟩ := hstP e0 he0
    induction hchain with
    | refl =>
      obtain ⟨j', hj1, -, hf, hfs⟩ := stage_face_conv η a (N := (-a).toNat) (i := (t' - a).toNat) true
        hf0
      have e1 : a + (((t' - a).toNat : ℕ) : ℤ) = t' := by omega
      rw [e1] at hfs
      refine ⟨a + (j' : ℤ), rightFace_seed ht'P hfs, by omega, ?_⟩
      have : (a + (j' : ℤ) - a).toNat = j' := by omega
      rw [this]; exact hf
    | @tail b c _ hbc ih =>
      obtain ⟨jb, hjbR, hajb, hb⟩ := ih
      have key : ∀ x y, stFaceAdj (stage η a (-a).toNat) (stP (stage η a (-a).toNat)) x y →
          ∃ jx jy : ℕ, 1 ≤ jx ∧ 1 ≤ jy ∧ x = lamId (shiftSeq η a) jx ∧ y = lamId (shiftSeq η a) jy ∧
            (a + (jx : ℤ) ∈ RightFacesPlane η (stPlaneP η) ↔
              a + (jy : ℤ) ∈ RightFacesPlane η (stPlaneP η)) := by
        rintro x y ⟨e, he, heP, hx, hy⟩
        have hpres : ((stage η a (-a).toNat).edge e).missing = false := by
          by_contra hm
          have hm' : ((stage η a (-a).toNat).edge e).missing = true := by simpa using hm
          rcases hs.geo.miss e he hm' with hu | hl
          · exact heP (Or.inr hu)
          · obtain ⟨rl, hrl, hd, -⟩ := faceIdOfDart_spec hy
            exact outer_disjoint_face hs hrl hd
              (mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inr ⟨e, hl, rfl⟩))))
        obtain ⟨ie, hie, rfl⟩ := present_is_lam (shiftSeq η a) (-a).toNat e he hpres
        obtain ⟨jx, hjx1, -, hfx, hfsx⟩ := stage_face_conv η a (N := (-a).toNat) (i := ie) false
          hx
        obtain ⟨jy, hjy1, -, hfy, hfsy⟩ := stage_face_conv η a (N := (-a).toNat) (i := ie) true
          hy
        refine ⟨jx, jy, hjx1, hjy1, hfx, hfy, ?_⟩
        have htcP : a + (ie : ℤ) ∉ stPlaneP η := by
          intro hP
          have := hPconv (a + (ie : ℤ)) (by omega) (by omega) hP ⟨a + (jy : ℤ), hfsy, by omega⟩
          have e1 : (a + (ie : ℤ) - a).toNat = ie := by omega
          rw [e1] at this
          exact heP this
        exact (rightFaces_closed η (stPlaneP η)) _ htcP _ _ hfsx hfsy
      have hbj : ∀ jx : ℕ, b = lamId (shiftSeq η a) jx → jb = a + (jx : ℤ) := by
        intro jx h
        rw [hb] at h
        have := lamId_inj _ h
        omega
      rcases hbc with h | h
      · obtain ⟨jx, jy, hjx1, hjy1, hx, hy, hiff⟩ := key b c h
        have := hbj jx hx
        subst this
        refine ⟨a + (jy : ℤ), hiff.1 hjbR, by omega, ?_⟩
        have : (a + (jy : ℤ) - a).toNat = jy := by omega
        rw [this]; exact hy
      · obtain ⟨jx, jy, hjx1, hjy1, hx, hy, hiff⟩ := key c b h
        have := hbj jy hy
        subst this
        refine ⟨a + (jx : ℤ), hiff.2 hjbR, by omega, ?_⟩
        have : (a + (jx : ℤ) - a).toNat = jx := by omega
        rw [this]; exact hx
  rcases hmem with hP | ⟨hlt, f, hf, hfd⟩
  · obtain ⟨t', ht'P, hat', h⟩ := hstP _ hP
    have := lamId_inj _ h
    have : t = t' := by omega
    exact Or.inl (this ▸ ht'P)
  · obtain ⟨j, hjR, haj, rfl⟩ := hK f hf
    right
    have e1 : a + (((t - a).toNat : ℕ) : ℤ) = t := by omega
    rcases hfd with h | h
    · obtain ⟨j', -, -, hfj, hfs⟩ := stage_face_conv η a (N := (-a).toNat) (i := (t - a).toNat) false
        h
      rw [e1] at hfs
      have := lamId_inj _ hfj
      have e3 : a + (j' : ℤ) = j := by omega
      rw [e3] at hfs
      exact ⟨j, hjR, Or.inl hfs⟩
    · obtain ⟨j', -, -, hfj, hfs⟩ := stage_face_conv η a (N := (-a).toNat) (i := (t - a).toNat) true
        h
      rw [e1] at hfs
      have := lamId_inj _ hfj
      have e3 : a + (j' : ℤ) = j := by omega
      rw [e3] at hfs
      exact ⟨j, hjR, Or.inr hfs⟩

/-- **S2f, soundness**, almost surely: a past edge outside `ι(M̂'_{τ₁,∞})` is outside `stD (m_{a,0})`. -/
theorem ae_stage_region_sound (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I))
      (t : ℤ), t ≤ 0 → t ∉ I.tm '' hatEdges' ξ (tau1Z ξ) → ∀ᶠ a in atBot,
      lamId (shiftSeq (Transport.Psi ξ) a) (t - a).toNat ∉ stD (stage (Transport.Psi ξ) a (-a).toNat) := by
  filter_upwards [ae_planeReg W, ae_planeReg_psi W, ae_tauK_isSome W, ae_tauK_one_psi W,
    jordan_ae W, ae_region_eq W] with ξ hR hR' hτ hτ' hJ hreg I hF t ht htE
  obtain ⟨hE, -⟩ := hreg I hF
  obtain ⟨F⟩ := hF
  have h1 : (tauK (shiftSeq ξ 0) 1).isSome := by
    obtain ⟨n, hn⟩ := hτ 1
    rw [hn]; rfl
  obtain ⟨hex, hle, hset⟩ := mirror_rightInPath hR hR' I F hJ h1 hτ'
  obtain ⟨g1, -⟩ := geo_root hR.osc hR'.osc I h1 hτ'
  have hg : Glue (Transport.Psi ξ) (I.tm (tau1Z ξ), false) (0, true) :=
    (MirrorPlaneIso.quot_eq_iff_glue _ _ _).1 (leftOutPlane_vtx g1)
  have hPeq : betaRLSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) ∪
      betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) = stPlaneP (Transport.Psi ξ) := by
    rw [betaRVSet_eq_betaR hg]
    ext s
    simp only [stPlaneP, Set.mem_union, Set.mem_ofPred_eq, hset]
  rw [hE] at htE
  filter_upwards [eventually_le_atBot t, eventually_le_atBot (0 : ℤ)] with a hat ha hmem
  apply htE
  rcases stage_stD_sound hR' hex (fun i s h => (hle i s h).1) ha hat ht hmem with h | h
  · exact Or.inl (by rw [hPeq]; exact h)
  · exact Or.inr ⟨ht, by rw [hPeq]; exact h⟩

end BipolarBusemann

end
