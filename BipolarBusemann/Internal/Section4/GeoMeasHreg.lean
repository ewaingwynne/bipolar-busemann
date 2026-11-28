module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasMain
public import BipolarBusemann.Internal.Section4.GeoMeasRegionPlane
public import BipolarBusemann.Internal.Section4.GeoMeasRegionStage
public import BipolarBusemann.Internal.Section4.GeoMeasRegionLocal
public import BipolarBusemann.Internal.Section4.GeoMeasRegionCert
public import BipolarBusemann.Internal.Section4.GeoMeasRegionSoundMain
public import BipolarBusemann.Internal.Section4.GeoMeasSameBall

/-!
# HREG-S2, assembly: `hreg` from the same-start ball engine (S1) and the local stage agreement (conditional)

`planeSubBall_reading`: the classes of an existing plane sub-map ball are the eventual stage readings.

`ballPastSub_eq_some_of_eventually`: a class sequence read eventually on the past stages is the past ball.

`planeSubBall_eq_ballPastSub_of_local` (conditional helper): for one sequence `η`, the plane sub-map ball on
`(E, X)` rooted at `λ_{τ̄}` (`τ̄` the rightmost out-edge of `x̄₁`) is the past ball of the stage-level data
`(stD, stX, stρ)`, given
* `hS1`: the same-start ball engine of packet S1 (`ballCls_ksub_eq_of_sameStart`, specialised to two stages
  `stageN ζ K`, `stageN ζ (K + j)` of the same run), and
* `hloc`: the local stage agreement (S2f and S2g): for every radius `r`, for all sufficiently negative `a` and all
  sufficiently large `k`, a vertex predicate `V` that holds on the radius-`r` reach of every restriction of
  `m_{a,0}` to `stD`, at whose vertices `stD (m_{a,0})` and the `E`-edges of `m_{a,a+k}` agree, carry the same
  flags, and no `E`-edge of `m_{a,a+k}` is new.

`ae_hreg_of_region` (conditional helper): the almost sure form, with `hloc` discharged by
`stage_local_of_region` (S2g) from the region certificates `hRD`, `hRP` (S2f).

`ae_hreg_of_sound`, `geo_functional_of_sound` (conditional helpers): the same with `hRP` proved
(`ae_stage_path`) and `hRD` reduced to its soundness half (`ae_stage_region_complete` is proved).

`ae_hreg`, `geo_functional` (GEO-5, statement of the design §3.4): unconditional, with S1
(`ballCls_ksub_eq_of_sameStart`, `sameStart_stageN`, `firstRet_stageN`) and `ae_stage_region_sound`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter KState Internal.Section4 Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- The classes of an existing plane sub-map ball are the eventual stage readings. -/
theorem planeSubBall_reading {η : ℤ → Step} {E X : Set ℤ} {root : ℤ} {x : LocalMap}
    (h : planeSubBall η E X root = some x) (r : ℕ) :
    ∀ᶠ a in atBot, ∀ᶠ k in atTop,
      IsBallAtSub r (stage η a k) {e | ∃ t ∈ E, planeEdgeTime η a k e = some t}
        {e | ∃ t ∈ X, planeEdgeTime η a k e = some t} (2 * lamId (shiftSeq η a) (root - a).toNat) (x.1 r) := by
  classical
  unfold planeSubBall localOfRel at h
  split_ifs at h with hex
  have := Option.some.inj h
  rw [← this]
  exact hex.choose_spec.1 r

/-- A class sequence read eventually on the past stages is the past ball. -/
theorem ballPastSub_eq_some_of_eventually {η : ℤ → Step} {D X : KState → Set ℕ} {ρ : KState → ℕ}
    {x : LocalMap}
    (h : ∀ r : ℕ, ∀ᶠ a in atBot,
      IsBallAtSub r (stage η a (-a).toNat) (D (stage η a (-a).toNat)) (X (stage η a (-a).toNat))
        (2 * ρ (stage η a (-a).toNat)) (x.1 r)) :
    ballPastSub η D X ρ = some x := by
  classical
  have huniq : ∀ y : LocalMap, (∀ r : ℕ, ∀ᶠ a in atBot,
      IsBallAtSub r (stage η a (-a).toNat) (D (stage η a (-a).toNat)) (X (stage η a (-a).toNat))
        (2 * ρ (stage η a (-a).toNat)) (y.1 r)) → y = x := by
    intro y hy
    apply Subtype.ext
    funext r
    obtain ⟨a, h1, h2⟩ := ((hy r).and (h r)).exists
    exact Meas.isBallAtSub_unique h1 h2
  have hex1 : ∃! y : LocalMap, ∀ r : ℕ, ∀ᶠ a in atBot,
      IsBallAtSub r (stage η a (-a).toNat) (D (stage η a (-a).toNat)) (X (stage η a (-a).toNat))
        (2 * ρ (stage η a (-a).toNat)) (y.1 r) := ⟨x, h, huniq⟩
  unfold ballPastSub localOfRel
  rw [dif_pos hex1]
  congr 1
  exact hex1.unique hex1.choose_spec.1 h

/-- **The assembly for one sequence** (conditional helper): S1 (`hS1`) and the local stage agreement (`hloc`)
give the identification of the plane sub-map ball with the past ball. -/
theorem planeSubBall_eq_ballPastSub_of_local {η : ℤ → Step} (hO : OscZ η) (hV : VertexExh η)
    {E X : Set ℤ} {τ : ℤ} (hτ : rightOutPlane η 0 true = some τ) (hτE : τ ∈ E)
    (hS1 : ∀ (ζ : ℕ → Step) (K j : ℕ) {D X D' X' : Set ℕ} {r0 N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
      (KA : KSub (stageN ζ K) D X r0 A) (KA' : KSub (stageN ζ (K + j)) D' X' r0 A') (r : ℕ)
      (V : ℕ → Prop) (_ : ∀ x ∈ A.Reach r, V ((stageN ζ K).vt (KA.e x).1))
      (_ : ∀ e, e < (stageN ζ K).E.length →
        (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) → (e ∈ D ↔ e ∈ D'))
      (_ : ∀ e', e' < (stageN ζ (K + j)).E.length → e' ∈ D' →
        (∃ d', d' < 2 * (stageN ζ (K + j)).E.length ∧ d' / 2 = e' ∧ V ((stageN ζ (K + j)).vt d')) →
        e' < (stageN ζ K).E.length)
      (_ : ∀ e, e < (stageN ζ K).E.length → e ∈ D →
        (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) →
        ((e ∈ X ∨ ((stageN ζ K).E[e]?.map ERec.missing) = some true) ↔
          (e ∈ X' ∨ ((stageN ζ (K + j)).E[e]?.map ERec.missing) = some true))),
      ballCls A' r = ballCls A r)
    (hloc : ∀ r : ℕ, ∀ᶠ a in atBot, ∀ᶠ k in atTop, ∃ V : ℕ → Prop,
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
            ((stage η a k).E[e]?.map ERec.missing) = some true)))) :
    planeSubBall η E X τ = ballPastSub η stD stX stρ := by
  obtain ⟨x, hx⟩ := planeSubBall_exists hV E X hτE
  rw [hx]
  symm
  refine ballPastSub_eq_some_of_eventually fun r => ?_
  filter_upwards [planeSubBall_reading hx r, stage_root hO hτ, hloc r] with a h1 h2 h3
  obtain ⟨hne, hρ, -⟩ := h2
  obtain ⟨k, ⟨hk1, hk3⟩, hk2⟩ := ((h1.and h3).and (eventually_ge_atTop (-a).toNat)).exists
  obtain ⟨j, rfl⟩ : ∃ j, k = (-a).toNat + j := ⟨k - (-a).toNat, by omega⟩
  obtain ⟨V, hV1, hV2, hV3, hV4⟩ := hk3
  obtain ⟨N', A', ⟨KA'⟩, hc⟩ := hk1
  -- the restriction of the past stage
  have hmem : stρ (stage η a (-a).toNat) ∈ (stage η a (-a).toNat).UR := by
    unfold stρ
    cases hU : (stage η a (-a).toNat).UR with
    | nil => exact absurd hU hne
    | cons y l => simp
  have hlt := stage_ur_lt η a (-a).toNat _ hmem
  obtain ⟨N, A, ⟨KA⟩⟩ := p41_exists_ksub (good_stage η a (-a).toNat) (stD (stage η a (-a).toNat))
    (stX (stage η a (-a).toNat)) (r0 := 2 * stρ (stage η a (-a).toNat))
    ⟨by change 2 * _ < 2 * (stageN (shiftSeq η a) (-a).toNat).E.length; omega, by
      rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact mem_stD_of_mem_UR hmem⟩
  refine ⟨N, A, ⟨KA⟩, ?_⟩
  rw [← hc]
  rw [← hρ] at KA'
  exact (hS1 (shiftSeq η a) (-a).toNat j KA KA' r V (hV1 N A KA) hV2 hV3 hV4).symm

/-- **`hreg`, almost surely, from S1 and the region certificates** (conditional helper): `hS1` is the
same-start ball engine of packet S1 for two stages of one run; `hRD` is the region certificate S2f
(`ae_stage_region` of the interface) and `hRP` its analogue for the flagged path. -/
theorem ae_hreg_of_region (W : Weights)
    (hS1 : ∀ (ζ : ℕ → Step) (K j : ℕ) {D X D' X' : Set ℕ} {r0 N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
      (KA : KSub (stageN ζ K) D X r0 A) (KA' : KSub (stageN ζ (K + j)) D' X' r0 A') (r : ℕ)
      (V : ℕ → Prop) (_ : ∀ x ∈ A.Reach r, V ((stageN ζ K).vt (KA.e x).1))
      (_ : ∀ e, e < (stageN ζ K).E.length →
        (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) → (e ∈ D ↔ e ∈ D'))
      (_ : ∀ e', e' < (stageN ζ (K + j)).E.length → e' ∈ D' →
        (∃ d', d' < 2 * (stageN ζ (K + j)).E.length ∧ d' / 2 = e' ∧ V ((stageN ζ (K + j)).vt d')) →
        e' < (stageN ζ K).E.length)
      (_ : ∀ e, e < (stageN ζ K).E.length → e ∈ D →
        (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) →
        ((e ∈ X ∨ ((stageN ζ K).E[e]?.map ERec.missing) = some true) ↔
          (e ∈ X' ∨ ((stageN ζ (K + j)).E[e]?.map ERec.missing) = some true))),
      ballCls A' r = ballCls A r)
    (hRD : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I))
      (t : ℤ), t ≤ 0 → ∀ᶠ a in atBot,
      (lamId (shiftSeq (Transport.Psi ξ) a) (t - a).toNat ∈ stD (stage (Transport.Psi ξ) a (-a).toNat) ↔
        t ∈ I.tm '' hatEdges' ξ (tau1Z ξ)))
    (hRP : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I))
      (t : ℤ), t ≤ 0 → ∀ᶠ a in atBot,
      (lamId (shiftSeq (Transport.Psi ξ) a) (t - a).toNat ∈ stX (stage (Transport.Psi ξ) a (-a).toNat) ↔
        t ∈ I.tm '' hatMissing' ξ (tau1Z ξ))) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I)),
      planeSubBall (Transport.Psi ξ) (I.tm '' hatEdges' ξ (tau1Z ξ)) (I.tm '' hatMissing' ξ (tau1Z ξ))
          (I.tm ((betaV ξ (tau1Z ξ) 1).getD (tau1Z ξ))) =
        ballPastSub (Transport.Psi ξ) stD stX stρ := by
  filter_upwards [ae_planeReg W, ae_planeReg_psi W, ae_region_eq W, ae_mirror_root W, ae_geo_root_quad W,
    ae_geo_past W, hRD, hRP] with ξ hR hR' hreg hroot hRQ hpast hD hP I hF
  obtain ⟨hE, hX⟩ := hreg I hF
  obtain ⟨⟨hl', hr⟩, -⟩ := hRQ I
  obtain ⟨F⟩ := hF
  have hg : Glue (Transport.Psi ξ) (I.tm (tau1Z ξ), false) (0, true) :=
    (MirrorPlaneIso.quot_eq_iff_glue _ _ _).1 (leftOutPlane_vtx hl')
  have hBV : ∀ t, (∃ p : ℕ+, betaR (Transport.Psi ξ) 0 p = some t) →
      t ∈ betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) := by
    intro t ht
    rw [betaRVSet_eq_betaR hg]; exact ht
  have hBE : ∀ t, (∃ p : ℕ+, betaR (Transport.Psi ξ) 0 p = some t) →
      t ∈ I.tm '' hatEdges' ξ (tau1Z ξ) := by
    intro t ht
    rw [hE]; exact Or.inl (Or.inr (hBV t ht))
  have hBX : ∀ t, (∃ p : ℕ+, betaR (Transport.Psi ξ) 0 p = some t) →
      t ∈ I.tm '' hatMissing' ξ (tau1Z ξ) := by
    intro t ht
    rw [hX]; exact Or.inr (hBV t ht)
  have hEpos : ∀ t ∈ I.tm '' hatEdges' ξ (tau1Z ξ), 0 < t →
      ∃ p : ℕ+, betaR (Transport.Psi ξ) 0 p = some t := by
    rintro _ ⟨t, ht, rfl⟩ h0
    rcases hpast I F t ht with h | h
    · omega
    · exact h
  rw [hroot I]
  exact planeSubBall_eq_ballPastSub_of_local hR'.osc hR'.exh hr (hBE _ ⟨1, hr⟩) hS1
    (stage_local_of_region hR'.osc hR'.exh hr hBE hBX hEpos (hD I ⟨F⟩) (hP I ⟨F⟩))

/-- **`hreg`, almost surely, from S1 and the soundness half of the region certificate** (conditional
helper): `hS1` is the same-start ball engine of packet S1 for two stages of one run; `hsound` says that a past
edge outside `ι(M̂'_{τ₁,∞})` is eventually outside `stD (m_{a,0})`.  The completeness half
(`ae_stage_region_complete`) and the flagged path certificate (`ae_stage_path`) are proved. -/
theorem ae_hreg_of_sound (W : Weights)
    (hS1 : ∀ (ζ : ℕ → Step) (K j : ℕ) {D X D' X' : Set ℕ} {r0 N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
      (KA : KSub (stageN ζ K) D X r0 A) (KA' : KSub (stageN ζ (K + j)) D' X' r0 A') (r : ℕ)
      (V : ℕ → Prop) (_ : ∀ x ∈ A.Reach r, V ((stageN ζ K).vt (KA.e x).1))
      (_ : ∀ e, e < (stageN ζ K).E.length →
        (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) → (e ∈ D ↔ e ∈ D'))
      (_ : ∀ e', e' < (stageN ζ (K + j)).E.length → e' ∈ D' →
        (∃ d', d' < 2 * (stageN ζ (K + j)).E.length ∧ d' / 2 = e' ∧ V ((stageN ζ (K + j)).vt d')) →
        e' < (stageN ζ K).E.length)
      (_ : ∀ e, e < (stageN ζ K).E.length → e ∈ D →
        (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) →
        ((e ∈ X ∨ ((stageN ζ K).E[e]?.map ERec.missing) = some true) ↔
          (e ∈ X' ∨ ((stageN ζ (K + j)).E[e]?.map ERec.missing) = some true))),
      ballCls A' r = ballCls A r)
    (hsound : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I))
      (t : ℤ), t ≤ 0 → t ∉ I.tm '' hatEdges' ξ (tau1Z ξ) → ∀ᶠ a in atBot,
      lamId (shiftSeq (Transport.Psi ξ) a) (t - a).toNat ∉ stD (stage (Transport.Psi ξ) a (-a).toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I)),
      planeSubBall (Transport.Psi ξ) (I.tm '' hatEdges' ξ (tau1Z ξ)) (I.tm '' hatMissing' ξ (tau1Z ξ))
          (I.tm ((betaV ξ (tau1Z ξ) 1).getD (tau1Z ξ))) =
        ballPastSub (Transport.Psi ξ) stD stX stρ := by
  refine ae_hreg_of_region W hS1 ?_ (ae_stage_path W)
  filter_upwards [hsound, ae_stage_region_complete W] with ξ h1 h2 I hF t ht
  by_cases hE : t ∈ I.tm '' hatEdges' ξ (tau1Z ξ)
  · filter_upwards [h2 I hF t ht hE] with a ha using ⟨fun _ => hE, fun _ => ha⟩
  · filter_upwards [h1 I hF t ht hE] with a ha using ⟨fun h => absurd h ha, fun h => absurd h hE⟩

/-- **`geo_functional` (GEO-5) from S1 and the soundness half of the region certificate** (conditional
helper). -/
theorem geo_functional_of_sound (W : Weights)
    (hS1 : ∀ (ζ : ℕ → Step) (K j : ℕ) {D X D' X' : Set ℕ} {r0 N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
      (KA : KSub (stageN ζ K) D X r0 A) (KA' : KSub (stageN ζ (K + j)) D' X' r0 A') (r : ℕ)
      (V : ℕ → Prop) (_ : ∀ x ∈ A.Reach r, V ((stageN ζ K).vt (KA.e x).1))
      (_ : ∀ e, e < (stageN ζ K).E.length →
        (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) → (e ∈ D ↔ e ∈ D'))
      (_ : ∀ e', e' < (stageN ζ (K + j)).E.length → e' ∈ D' →
        (∃ d', d' < 2 * (stageN ζ (K + j)).E.length ∧ d' / 2 = e' ∧ V ((stageN ζ (K + j)).vt d')) →
        e' < (stageN ζ K).E.length)
      (_ : ∀ e, e < (stageN ζ K).E.length → e ∈ D →
        (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) →
        ((e ∈ X ∨ ((stageN ζ K).E[e]?.map ERec.missing) = some true) ↔
          (e ∈ X' ∨ ((stageN ζ (K + j)).E[e]?.map ERec.missing) = some true))),
      ballCls A' r = ballCls A r)
    (hsound : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I))
      (t : ℤ), t ≤ 0 → t ∉ I.tm '' hatEdges' ξ (tau1Z ξ) → ∀ᶠ a in atBot,
      lamId (shiftSeq (Transport.Psi ξ) a) (t - a).toNat ∉ stD (stage (Transport.Psi ξ) a (-a).toNat)) :
    ∃ (G₁ : (Set.Iic (0 : ℤ) → Step) → Option LocalMap) (G₂ : (Set.Ici (1 : ℤ) → Step) → Option LocalMap),
      Measurable G₁ ∧ Measurable G₂ ∧
      ∀ᵐ ξ ∂W.lawZ, hatMap' (shiftSeq ξ (tau1Z ξ)) = G₁ (fun j : Set.Iic (0 : ℤ) => Transport.Psi ξ j) ∧
        hatMap (shiftSeq ξ (tau1Z ξ)) = G₂ (fun j : Set.Ici (1 : ℤ) => Transport.Psi ξ j) :=
  geo_functional_of_stage W stD stX stρ (ae_hreg_of_sound W hS1 hsound)

/-- The same-start ball engine of packet S1, for two stages of one run. -/
theorem ballCls_ksub_eq_stageN (ζ : ℕ → Step) (K j : ℕ) {D X D' X' : Set ℕ} {r0 N N' : ℕ}
    {A : RFMap N} {A' : RFMap N'}
    (KA : KSub (stageN ζ K) D X r0 A) (KA' : KSub (stageN ζ (K + j)) D' X' r0 A') (r : ℕ)
    (V : ℕ → Prop) (hV : ∀ x ∈ A.Reach r, V ((stageN ζ K).vt (KA.e x).1))
    (hD : ∀ e, e < (stageN ζ K).E.length →
      (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) → (e ∈ D ↔ e ∈ D'))
    (hD2 : ∀ e', e' < (stageN ζ (K + j)).E.length → e' ∈ D' →
      (∃ d', d' < 2 * (stageN ζ (K + j)).E.length ∧ d' / 2 = e' ∧ V ((stageN ζ (K + j)).vt d')) →
      e' < (stageN ζ K).E.length)
    (hflag : ∀ e, e < (stageN ζ K).E.length → e ∈ D →
      (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ V ((stageN ζ K).vt d)) →
      ((e ∈ X ∨ ((stageN ζ K).E[e]?.map ERec.missing) = some true) ↔
        (e ∈ X' ∨ ((stageN ζ (K + j)).E[e]?.map ERec.missing) = some true))) :
    ballCls A' r = ballCls A r :=
  ballCls_ksub_eq_of_sameStart (good_stageN ζ K) (good_stageN ζ (K + j))
    (by rw [stageN_eq_runSteps]; exact qExtra_runSteps _)
    (sameStart_stageN ζ K j) (firstRet_stageN ζ K j) KA KA' r V hV hD hD2 hflag

/-- **`hreg`**: almost surely, the plane sub-map class of `Ψ ξ` on `ι(M̂'_{τ₁,∞})` is the past ball of the
stage-level data `(stD, stX, stρ)`. -/
theorem ae_hreg (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I)),
      planeSubBall (Transport.Psi ξ) (I.tm '' hatEdges' ξ (tau1Z ξ)) (I.tm '' hatMissing' ξ (tau1Z ξ))
          (I.tm ((betaV ξ (tau1Z ξ) 1).getD (tau1Z ξ))) =
        ballPastSub (Transport.Psi ξ) stD stX stρ :=
  ae_hreg_of_sound W (fun ζ K j _ _ _ _ _ _ _ _ _ KA KA' r V hV hD hD2 hflag =>
    ballCls_ksub_eq_stageN ζ K j KA KA' r V hV hD hD2 hflag) (ae_stage_region_sound W)

/-- **GEO-5 (functional form).** -/
theorem geo_functional (W : Weights) :
    ∃ (G₁ : (Set.Iic (0 : ℤ) → Step) → Option LocalMap) (G₂ : (Set.Ici (1 : ℤ) → Step) → Option LocalMap),
      Measurable G₁ ∧ Measurable G₂ ∧
      ∀ᵐ ξ ∂W.lawZ, hatMap' (shiftSeq ξ (tau1Z ξ)) = G₁ (fun j : Set.Iic (0 : ℤ) => Transport.Psi ξ j) ∧
        hatMap (shiftSeq ξ (tau1Z ξ)) = G₂ (fun j : Set.Ici (1 : ℤ) => Transport.Psi ξ j) :=
  geo_functional_of_stage W stD stX stρ (ae_hreg W)

end BipolarBusemann

end
