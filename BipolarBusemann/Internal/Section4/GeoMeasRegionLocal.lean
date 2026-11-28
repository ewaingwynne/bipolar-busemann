module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasRegionStage
public import BipolarBusemann.Internal.Section4.PlaneSubMain
public import BipolarBusemann.Internal.Transport.Window

/-!
# HREG-S2, part 4: ball stability (S2g) — the local stage agreement from the region certificates

For a radius `r` take a stage `m_{a₁,a₁+k₁}` in which the radius-`r` ball around the tail of `λ_τ` is interior
(`exists_gsat`).  For `a ≤ a₁` and `a₁ + k₁ ≤ a + k`:

* `reach_window`: every dart of the radius-`r` reach of `m_{a,a+k}` lies on a present edge `λ_t` with
  `t ∈ [a₁, a₁ + k₁]` (the reach is the image of the reach of `m_{a₁,a₁+k₁}`, `reach_image_of_loc`);
* `kRF_reach_of_vt_eq`: the reach is a union of vertices.

`stage_local_of_region`: the local stage agreement (the hypothesis `hloc` of
`planeSubBall_eq_ballPastSub_of_local`) for the vertex predicate `V` = "a vertex of the radius-`r` reach of
`m_{a,a+k}`", given the two region certificates (S2f): for every `t ≤ 0`, for all sufficiently negative `a`,
`λ_t ∈ stD (m_{a,0}) ↔ t ∈ E` and `λ_t ∈ stX (m_{a,0}) ↔ t ∈ X`; and given that the edges of `E` of positive
time are exactly edges of `β̄_0^R`, which lie in `E` and in `X`.  The reach of a restriction of `m_{a,0}` lies
in the reach of `m_{a,a+k}` (`ksub_reach_sub_kRF`, `locDart_mem_reach`); an old edge of positive time at a
reached vertex is a stub of `UR (m_{a,0})` (it is missing, and a stub of `LL` never becomes active); an
`E`-edge of positive time in the window is one of the first stubs (`stage_UR_betaR`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter KState Internal.Section4 Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- The reach of `kRF` is a union of vertices. -/
theorem kRF_reach_of_vt_eq {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) (r : ℕ)
    {d d' : Fin (2 * s.E.length)} (hd : d ∈ (kRF s hs r0).Reach r) (h : s.vt d.1 = s.vt d'.1) :
    d' ∈ (kRF s hs r0).Reach r := by
  have hc : (kRF s hs r0).rot.SameCycle d d' := (kRF_sameCycle_iff hs r0 d d').2 h
  obtain ⟨i, -, hi⟩ := hc.exists_pow_eq'
  rw [← hi]
  exact Reach_rot_pow _ r hd i

/-- The darts of the radius-`r` reach of a large stage are on present edges with times in a fixed window. -/
theorem reach_window {η : ℤ → Step} {τ : ℤ} {r : ℕ} {a₁ : ℤ} {k₁ : ℕ} (hG : GSat η τ r a₁ k₁)
    {a : ℤ} {k : ℕ} (ha : a ≤ a₁) (hk : a₁ + k₁ ≤ a + k) (ht' : (τ - a).toNat ≤ k) :
    ∀ d' ∈ (kRF (stage η a k) (good_stage η a k)
        (rootFin (shiftSeq η a) k (τ - a).toNat ht')).Reach r,
      ∃ i ≤ k₁, d'.1 / 2 = lamId (shiftSeq η a) ((a₁ - a).toNat + i) ∧
        ((stage η a k).edge (d'.1 / 2)).missing = false := by
  obtain ⟨ht, hra, hGS⟩ := hG
  obtain ⟨π, ψ, hL, hinj, hlam, hend⟩ := exists_loc_embed_end η ha hk
  have hroot : (rootFin (shiftSeq η a) k (τ - a).toNat ht').1 =
      pD π (rootFin (shiftSeq η a₁) k₁ (τ - a₁).toNat ht).1 := by
    show 2 * lamId (shiftSeq η a) (τ - a).toNat = pD π (2 * lamId (shiftSeq η a₁) (τ - a₁).toNat)
    rw [pD_fwd, hlam _ ht]
    congr 2
    omega
  intro d' hd'
  rw [reach_image_of_loc (good_stage η a₁ k₁) (good_stage η a k) hL _ _ hroot r hGS] at hd'
  obtain ⟨d, hd, rfl⟩ := hd'
  have hp : ((stage η a₁ k₁).edge (d.1 / 2)).missing = false :=
    (hGS d hd).present (good_stage η a₁ k₁) rfl d.2
  have hlt : d.1 / 2 < (stageN (shiftSeq η a₁) k₁).E.length := by
    have := d.2
    change d.1 < 2 * (stageN (shiftSeq η a₁) k₁).E.length at this
    omega
  obtain ⟨i, hi, hl⟩ := present_is_lam (shiftSeq η a₁) k₁ (d.1 / 2) hlt hp
  refine ⟨i, hi, ?_, ?_⟩
  · show pD π d.1 / 2 = _
    rw [pD_div, ← hl, hlam i hi]
  · show ((stage η a k).edge (pD π d.1 / 2)).missing = false
    rw [pD_div]
    exact hL.pres _ hlt hp

/-- **S2g: the local stage agreement from the region certificates.** -/
theorem stage_local_of_region {η : ℤ → Step} (hO : OscZ η) (hV : VertexExh η)
    {E X : Set ℤ} {τ : ℤ} (hτ : rightOutPlane η 0 true = some τ)
    (hBE : ∀ t, (∃ p : ℕ+, betaR η 0 p = some t) → t ∈ E)
    (hBX : ∀ t, (∃ p : ℕ+, betaR η 0 p = some t) → t ∈ X)
    (hEpos : ∀ t ∈ E, 0 < t → ∃ p : ℕ+, betaR η 0 p = some t)
    (hRD : ∀ t : ℤ, t ≤ 0 → ∀ᶠ a in atBot,
      (lamId (shiftSeq η a) (t - a).toNat ∈ stD (stage η a (-a).toNat) ↔ t ∈ E))
    (hRP : ∀ t : ℤ, t ≤ 0 → ∀ᶠ a in atBot,
      (lamId (shiftSeq η a) (t - a).toNat ∈ stX (stage η a (-a).toNat) ↔ t ∈ X)) :
    ∀ r : ℕ, ∀ᶠ a in atBot, ∀ᶠ k in atTop, ∃ V : ℕ → Prop,
      (∀ (N : ℕ) (A : RFMap N) (KA : KSub (stage η a (-a).toNat) (stD (stage η a (-a).toNat))
          (stX (stage η a (-a).toNat)) (2 * stρ (stage η a (-a).toNat)) A),
        ∀ x ∈ A.Reach r, V ((stage η a (-a).toNat).vt (KA.e x).1)) ∧
      (∀ e, e < (stage η a (-a).toNat).E.length →
        (∃ d, d < 2 * (stage η a (-a).toNat).E.length ∧ d / 2 = e ∧ V ((stage η a (-a).toNat).vt d)) →
        (e ∈ stD (stage η a (-a).toNat) ↔ e ∈ {e | ∃ t ∈ E, planeEdgeTime η a k e = some t})) ∧
      (∀ e', e' < (stage η a k).E.length → e' ∈ {e | ∃ t ∈ E, planeEdgeTime η a k e = some t} →
        (∃ d', d' < 2 * (stage η a k).E.length ∧ d' / 2 = e' ∧ V ((stage η a k).vt d')) →
        e' < (stage η a (-a).toNat).E.length) ∧
      (∀ e, e < (stage η a (-a).toNat).E.length → e ∈ stD (stage η a (-a).toNat) →
        (∃ d, d < 2 * (stage η a (-a).toNat).E.length ∧ d / 2 = e ∧ V ((stage η a (-a).toNat).vt d)) →
        ((e ∈ stX (stage η a (-a).toNat) ∨
            ((stage η a (-a).toNat).E[e]?.map ERec.missing) = some true) ↔
          (e ∈ {e | ∃ t ∈ X, planeEdgeTime η a k e = some t} ∨
            ((stage η a k).E[e]?.map ERec.missing) = some true))) := by
  intro r
  obtain ⟨a₁, k₁, hG⟩ := exists_gsat hV τ r
  have hW1 : ∀ᶠ a in atBot, ∀ t ∈ Set.Icc a₁ (a₁ + (k₁ : ℤ)), t ≤ 0 →
      ((lamId (shiftSeq η a) (t - a).toNat ∈ stD (stage η a (-a).toNat) ↔ t ∈ E) ∧
        (lamId (shiftSeq η a) (t - a).toNat ∈ stX (stage η a (-a).toNat) ↔ t ∈ X)) := by
    rw [Filter.eventually_all_finite (Set.finite_Icc _ _)]
    intro t _
    by_cases h0 : t ≤ 0
    · filter_upwards [hRD t h0, hRP t h0] with a h1 h2 _ using ⟨h1, h2⟩
    · exact Eventually.of_forall fun a h => absurd h h0
  have hW2 : ∀ᶠ a in atBot, ∀ t ∈ Set.Icc a₁ (a₁ + (k₁ : ℤ)), 0 < t → t ∈ E →
      lamId (shiftSeq η a) (t - a).toNat ∈ (stage η a (-a).toNat).UR := by
    rw [Filter.eventually_all_finite (Set.finite_Icc _ _)]
    intro t _
    by_cases h0 : 0 < t ∧ t ∈ E
    · obtain ⟨p, hp⟩ := hEpos t h0.2 h0.1
      filter_upwards [stage_UR_betaR hO ((p : ℕ) - 1)] with a ha _ _
      obtain ⟨e, he, hee⟩ := ha
      have hpp : Nat.succPNat ((p : ℕ) - 1) = p := by
        apply PNat.eq
        have := p.pos
        simp only [Nat.succPNat_coe, Nat.succ_eq_add_one]
        omega
      rw [hpp, hp] at hee
      obtain ⟨-, h2⟩ := lamId_of_evLim_planeEdgeTime hee
      rw [h2]
      exact List.mem_of_getElem? he
    · exact Eventually.of_forall fun a h1 h2 => absurd ⟨h1, h2⟩ h0
  filter_upwards [hW1, hW2, eventually_le_atBot a₁, eventually_le_atBot (0 : ℤ), stage_root hO hτ]
    with a h1 h2 haa ha0 hroot
  obtain ⟨hne, hρ, haτ⟩ := hroot
  filter_upwards [eventually_ge_atTop ((a₁ + (k₁ : ℤ) - a).toNat), eventually_ge_atTop (-a).toNat,
    eventually_ge_atTop (τ - a).toNat] with k hk1 hk2 hk3
  have hs := good_stage η a (-a).toNat
  have hS := good_stage η a k
  have hLoc : Loc (stage η a (-a).toNat) (stage η a k) id id := loc_stageN_ext (shiftSeq η a) hk2
  have hEmono : (stage η a (-a).toNat).E.length ≤ (stage η a k).E.length :=
    stageN_E_mono (shiftSeq η a) hk2
  have hvt : ∀ d, d < 2 * (stage η a (-a).toNat).E.length →
      (stage η a k).vt d = (stage η a (-a).toNat).vt d := by
    intro d hd
    have := vt_pD hLoc hd
    rwa [pD_id] at this
  have hmS : ∀ (st : KState) (e : ℕ), e < st.E.length →
      (((st.E[e]?).map ERec.missing) = some true ↔ (st.edge e).missing = true) := by
    intro st e he
    have := edge_missing_iff (s := st) (d := 2 * e) (by omega)
    have e2 : 2 * e / 2 = e := by omega
    rwa [e2] at this
  -- the vertex predicate
  let V : ℕ → Prop := fun v => ∃ d' ∈ (kRF (stage η a k) hS
    (rootFin (shiftSeq η a) k (τ - a).toNat hk3)).Reach r, (stage η a k).vt d'.1 = v
  have key : ∀ d'', d'' < 2 * (stage η a k).E.length → V ((stage η a k).vt d'') →
      ∃ t ∈ Set.Icc a₁ (a₁ + (k₁ : ℤ)), d'' / 2 = lamId (shiftSeq η a) (t - a).toNat ∧
        ((stage η a k).edge (d'' / 2)).missing = false := by
    rintro d'' hd'' ⟨d', hd', hv⟩
    have hmem := kRF_reach_of_vt_eq hS _ r hd' (d' := ⟨d'', hd''⟩) hv
    obtain ⟨i, hi, h1', h2'⟩ := reach_window hG haa (by omega) hk3 _ hmem
    refine ⟨a₁ + (i : ℤ), ⟨by omega, by omega⟩, ?_, h2'⟩
    rw [h1']
    congr 1
    omega
  have keyold : ∀ e, e < (stage η a (-a).toNat).E.length →
      (∃ d, d < 2 * (stage η a (-a).toNat).E.length ∧ d / 2 = e ∧ V ((stage η a (-a).toNat).vt d)) →
      ∃ t ∈ Set.Icc a₁ (a₁ + (k₁ : ℤ)), e = lamId (shiftSeq η a) (t - a).toNat ∧
        ((stage η a k).edge e).missing = false := by
    rintro e he ⟨d, hd, rfl, hVd⟩
    rw [← hvt d hd] at hVd
    exact key d (by omega) hVd
  have htime : ∀ t ∈ Set.Icc a₁ (a₁ + (k₁ : ℤ)),
      planeEdgeTime η a k (lamId (shiftSeq η a) (t - a).toNat) = some t := by
    intro t ht
    have hi : (t - a).toNat ≤ k := by have := ht.2; omega
    rw [planeEdgeTime_lamId η a hi]
    congr 1
    have := ht.1
    omega
  have memD : ∀ t ∈ Set.Icc a₁ (a₁ + (k₁ : ℤ)), ∀ Y : Set ℤ,
      ((∃ t' ∈ Y, planeEdgeTime η a k (lamId (shiftSeq η a) (t - a).toNat) = some t') ↔
        t ∈ Y) := by
    intro t ht Y
    constructor
    · rintro ⟨t', ht', h⟩
      rw [htime t ht] at h
      rw [Option.some.inj h]; exact ht'
    · intro h
      exact ⟨t, h, htime t ht⟩
  have hURf : ∀ t ∈ Set.Icc a₁ (a₁ + (k₁ : ℤ)), 0 < t →
      lamId (shiftSeq η a) (t - a).toNat < (stage η a (-a).toNat).E.length →
      lamId (shiftSeq η a) (t - a).toNat ∈ (stage η a (-a).toNat).UR ∧
        ∃ p : ℕ+, betaR η 0 p = some t := by
    intro t ht h0 he
    have hmiss : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) (t - a).toNat)).missing = true := by
      by_contra hp
      have hp' : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) (t - a).toNat)).missing = false := by
        simpa using hp
      obtain ⟨j, hj, hl⟩ := present_is_lam (shiftSeq η a) (-a).toNat _ he hp'
      have := lamId_inj _ hl
      omega
    have hu : lamId (shiftSeq η a) (t - a).toNat ∈ (stage η a (-a).toNat).UR := by
      rcases hs.geo.miss _ he hmiss with hu | hl
      · exact hu
      · exact absurd rfl (ll_not_lam (shiftSeq η a) (-a).toNat _ hl (t - a).toNat)
    refine ⟨hu, ?_⟩
    have hur : t ∈ urTimes η a (-a).toNat := by
      refine ⟨_, hu, evLim_of_eventually _ _ (eventually_atTop.2 ⟨(t - a).toNat, fun k' hk' => ?_⟩)⟩
      rw [planeEdgeTime_lamId η a hk']
      congr 1
      have := ht.1
      omega
    have hU := bdy_U3 η hO 0
    have hmem : t ∈ {t | ∃ a ≤ 0, t ∈ urTimes η a (0 - a).toNat} := ⟨a, ha0, by rwa [zero_sub]⟩
    rw [hU] at hmem
    exact hmem
  have hmemρ : stρ (stage η a (-a).toNat) ∈ (stage η a (-a).toNat).UR := by
    unfold stρ
    cases hU : (stage η a (-a).toNat).UR with
    | nil => exact absurd hU hne
    | cons y l => simp
  have hr0 : 2 * stρ (stage η a (-a).toNat) < 2 * (stage η a (-a).toNat).E.length := by
    have := stage_ur_lt η a (-a).toNat _ hmemρ
    change 2 * _ < 2 * (stageN (shiftSeq η a) (-a).toNat).E.length
    omega
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro N A KA x hx
    have hx1 := ksub_reach_sub_kRF hs KA hr0 r x hx
    have hx2 := locDart_mem_reach hs hS hLoc ⟨2 * stρ (stage η a (-a).toNat), hr0⟩
      (rootFin (shiftSeq η a) k (τ - a).toNat hk3)
      (by show 2 * lamId (shiftSeq η a) (τ - a).toNat = pD id (2 * stρ (stage η a (-a).toNat))
          rw [pD_id, hρ]) r hx1
    refine ⟨_, hx2, ?_⟩
    show (stage η a k).vt (pD id (KA.e x).1) = _
    rw [pD_id]
    exact hvt _ (KA.e x).2.1
  · intro e he hex
    obtain ⟨t, ht, rfl, -⟩ := keyold e he hex
    rw [memD t ht E]
    by_cases h0 : t ≤ 0
    · exact (h1 t ht h0).1
    · obtain ⟨hu, hb⟩ := hURf t ht (by omega) he
      exact ⟨fun _ => hBE t hb, fun _ => mem_stD_of_mem_UR hu⟩
  · rintro e' he' hmem ⟨d', hd', rfl, hVd⟩
    obtain ⟨t, ht, hl, -⟩ := key d' hd' hVd
    rw [hl] at hmem ⊢
    have htE := (memD t ht E).1 hmem
    by_cases h0 : t ≤ 0
    · exact lamId_lt_ext (shiftSeq η a) (by omega)
    · exact stage_ur_lt η a (-a).toNat _ (h2 t ht (by omega) htE)
  · intro e he heD hex
    obtain ⟨t, ht, rfl, hpS⟩ := keyold e he hex
    rw [memD t ht X]
    by_cases h0 : t ≤ 0
    · have hps : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) (t - a).toNat)).missing = false :=
        stageN_present (shiftSeq η a) (show (t - a).toNat ≤ (-a).toNat by omega)
          (lamId_lt (shiftSeq η a) _) (lamId_present (shiftSeq η a) _)
      constructor
      · rintro (h | h)
        · exact Or.inl ((h1 t ht h0).2.1 h)
        · rw [(hmS _ _ he), hps] at h; simp at h
      · rintro (h | h)
        · exact Or.inl ((h1 t ht h0).2.2 h)
        · rw [(hmS _ _ (lt_of_lt_of_le he hEmono)), hpS] at h; simp at h
    · obtain ⟨hu, hb⟩ := hURf t ht (by omega) he
      exact ⟨fun _ => Or.inl (hBX t hb), fun _ => Or.inl (mem_stX_of_mem_UR hu)⟩

end BipolarBusemann

end
