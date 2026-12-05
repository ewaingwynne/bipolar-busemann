module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HTransportRegion
public import BipolarBusemann.Internal.Section4.HTransportFlag
public import BipolarBusemann.Internal.Section4.HTransportIso
public import BipolarBusemann.Internal.Section4.HTransportHalf
public import BipolarBusemann.Internal.Section4.Lemma412TMirrorBall

/-!
# `HTransport`, part 6: the mirror class identity for corresponding edge sets

Setting of `HTransportGeod` (`QMirrorV ξ η n n' I`), `ζ_H = shiftSeq ξ n`, `ζ_G = shiftSeq η 0`,
`c = canonId ζ_H` (edges of `M(ẑ)` in `M_{n,∞}(ξ)`), `ι' = hatEdgeId η n'` (edges of `M(ẑ')` in `M_{0,∞}(η)`).

* `halfTimes_canon`, `halfTimes_hat`, `image_times_corr`: the plane times of images of corresponding edge sets.
* `flag_iso`: for corresponding side sets `D̂ ↔ D̂'` and flag sets `S ↔ S'`, at late stages there are mirror
  partial isomorphisms between the restrictions of `M_{0,∞}(η)` to `ι' D̂'` and of `M_{n,∞}(ξ)` to `c D̂`, with
  the flags `ι' S'`, `c S` (flagged S4 on both sides and `planeSubBall_mirror`).
* `eventually_present`: the edges of a finite set of active edges are eventually present.
* `mirror_class_core`: the class of the restriction of `M_{n,∞}(ξ)` to `c Ê` is the `MapWM.mirror` of the class of
  the restriction of `M_{0,∞}(η)` to `E_G`, when `Ê ↔ E_G` under the mirror, `E_G` is finite and reachable in the
  side `ι' D̂'`, and the marked darts correspond.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory Relation Filter BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

theorem eventually_present (ζ : ℕ → Step) {E : Set ℕ} (hfin : E.Finite)
    (hact : ∀ e ∈ E, IsActiveEdge ζ e) :
    ∀ᶠ k in atTop, ∀ e ∈ E, ¬ ((stageN ζ k).E[e]?.map ERec.missing = some true) := by
  refine (Filter.eventually_all_finite hfin).2 (fun e he => ?_)
  obtain ⟨j, rfl⟩ := hact e he
  filter_upwards [Filter.eventually_ge_atTop j] with k hk
  have hp := stageN_present ζ hk (lamId_lt ζ j) (lamId_present ζ j)
  have hlt := lamId_lt_ext ζ hk
  have := edge_missing_iff (s := stageN ζ k) (d := 2 * lamId ζ j) (by omega)
  rw [show 2 * lamId ζ j / 2 = lamId ζ j by omega] at this
  rw [this, hp]
  simp

section Times

variable {ξ η : ℤ → Step} {n n' : ℕ} {tm : ℤ ≃ ℤ}

theorem canonId_inj (hc : CmpCtx ξ n) {e e₂ : ℕ} (he : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e)
    (he₂ : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e₂)
    (h : canonId (shiftSeq ξ (n : ℤ)) e = canonId (shiftSeq ξ (n : ℤ)) e₂) : e = e₂ := by
  obtain ⟨i, rfl⟩ := he
  obtain ⟨i₂, rfl⟩ := he₂
  rw [canonId_lam, canonId_lam] at h
  rw [canon_jdict_inj hc.hL hc.hR (KState.lamId_inj _ h)]

theorem halfTimes_canon (S : Set ℕ) (hS : ∀ e ∈ S, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) :
    halfTimes ξ (n : ℤ) (canonId (shiftSeq ξ (n : ℤ)) '' S) =
      {t | ∃ i, lamId (Zhat (shiftSeq ξ (n : ℤ))) i ∈ S ∧
        t = (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)} := by
  ext t
  constructor
  · rintro ⟨j, ⟨e, he, hej⟩, rfl⟩
    obtain ⟨i, rfl⟩ := hS e he
    rw [canonId_lam] at hej
    have := KState.lamId_inj _ hej
    exact ⟨i, he, by rw [this]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨jdict (shiftSeq ξ (n : ℤ)) i, ⟨_, hi, canonId_lam _ i⟩, rfl⟩

theorem halfTimes_hat (S' : Set ℕ) (hS' : ∀ e ∈ S', IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e) :
    halfTimes η 0 (hatEdgeId η n' '' S') =
      {t | ∃ i', lamId (Zhat (shiftSeq η (n' : ℤ))) i' ∈ S' ∧
        t = (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i' : ℕ)} := by
  ext t
  constructor
  · rintro ⟨j, ⟨e, he, hej⟩, rfl⟩
    obtain ⟨i, rfl⟩ := hS' e he
    rw [hatEdgeId_lam] at hej
    have := KState.lamId_inj _ hej
    exact ⟨i, he, by rw [← this]; push_cast; ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨n' + jdict (shiftSeq η (n' : ℤ)) i, ⟨_, hi, hatEdgeId_lam η n' i⟩, by push_cast; ring⟩

theorem image_times_corr (M : QMirror ξ η n n' tm) {S S' : Set ℕ} (h : SetCorr ξ η n n' tm S S') :
    tm '' {t | ∃ i, lamId (Zhat (shiftSeq ξ (n : ℤ))) i ∈ S ∧
        t = (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)} =
      {t | ∃ i', lamId (Zhat (shiftSeq η (n' : ℤ))) i' ∈ S' ∧
        t = (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i' : ℕ)} := by
  ext s
  constructor
  · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨i', hi'⟩ := edgeCorr_exists M i
    exact ⟨i', (h _ _ ⟨i, i', rfl, rfl, hi'⟩).1 hi, hi'⟩
  · rintro ⟨i', hi', rfl⟩
    obtain ⟨i, hi⟩ := edgeCorr_exists M.symm i'
    have ht : tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) =
        (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i' : ℕ) := by
      rw [← hi, Equiv.apply_symm_apply]
    exact ⟨_, ⟨i, (h _ _ ⟨i, i', rfl, rfl, ht⟩).2 hi', rfl⟩, ht⟩

end Times

section Core

variable {ξ η : ℤ → Step} {n n' : ℕ} {I : MirrorPlaneIso ξ η} {x : LocalMap}

/-- **Mirror partial isomorphisms of the side restrictions, with flags.** -/
theorem flag_iso (M : QMirror ξ η n n' I.tm) (hV : VertexExh ξ) (hVη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror)
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (I.tm j))
    (htm' : ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (I.tm.symm j))
    (hGξ : ZlGoodSeq (shiftSeq ξ (n : ℤ))) (hGη : ZlGoodSeq (shiftSeq η 0))
    {DZ DZ' S S' : Set ℕ}
    (hDZ : ∀ e ∈ DZ, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e)
    (hDZ' : ∀ e ∈ DZ', IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e)
    (hS : ∀ e ∈ S, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e)
    (hS' : ∀ e ∈ S', IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e)
    (hD : SetCorr ξ η n n' I.tm DZ DZ') (hSc : SetCorr ξ η n n' I.tm S S') {i₀ i₀' : ℕ}
    (hr : lamId (Zhat (shiftSeq ξ (n : ℤ))) i₀ ∈ DZ) (hr' : lamId (Zhat (shiftSeq η (n' : ℤ))) i₀' ∈ DZ')
    (ht₀ : I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i₀ : ℕ)) =
      (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i₀' : ℕ)) (R : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ∃ f : ℕ → ℕ,
      MirrorRestrPartIso R (stageN (shiftSeq η 0) k) (stageN (shiftSeq ξ (n : ℤ)) k')
        (hatEdgeId η n' '' DZ') (hatEdgeId η n' '' S')
        (canonId (shiftSeq ξ (n : ℤ)) '' DZ) (canonId (shiftSeq ξ (n : ℤ)) '' S)
        (2 * hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀'))
        (2 * canonId (shiftSeq ξ (n : ℤ)) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i₀)) f := by
  have hactH : ∀ e ∈ canonId (shiftSeq ξ (n : ℤ)) '' DZ, IsActiveEdge (shiftSeq ξ (n : ℤ)) e := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨i, rfl⟩ := hDZ e he
    rw [canonId_lam]
    exact ⟨_, rfl⟩
  have hactG : ∀ e ∈ hatEdgeId η n' '' DZ', IsActiveEdge (shiftSeq η 0) e := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨i, rfl⟩ := hDZ' e he
    rw [hatEdgeId_lam]
    exact ⟨_, rfl⟩
  have hrH : lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i₀) ∈
      canonId (shiftSeq ξ (n : ℤ)) '' DZ := ⟨_, hr, canonId_lam _ _⟩
  have hrG : lamId (shiftSeq η 0) (n' + jdict (shiftSeq η (n' : ℤ)) i₀') ∈ hatEdgeId η n' '' DZ' :=
    ⟨_, hr', hatEdgeId_lam _ _ _⟩
  have eH := ballOfSub_eq_planeSubBall_flag hGξ (canonId (shiftSeq ξ (n : ℤ)) '' DZ)
    (canonId (shiftSeq ξ (n : ℤ)) '' S) hactH hrH
  have eG := ballOfSub_eq_planeSubBall_flag hGη (hatEdgeId η n' '' DZ') (hatEdgeId η n' '' S') hactG hrG
  rw [halfTimes_canon DZ hDZ, halfTimes_canon S hS] at eH
  rw [halfTimes_hat DZ' hDZ', halfTimes_hat S' hS', ← image_times_corr M hD, ← image_times_corr M hSc] at eG
  have hroot : (0 : ℤ) + ((n' + jdict (shiftSeq η (n' : ℤ)) i₀' : ℕ) : ℤ) =
      I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i₀ : ℕ)) := by
    rw [ht₀]; push_cast; ring
  rw [hroot, planeSubBall_mirror hV hVη h1 h2 I.tm htm htm' _ _ _, ← eH] at eG
  obtain ⟨c0, hc0⟩ : ∃ c0 : LocalMap, ballOfSub (shiftSeq ξ (n : ℤ)) (canonId (shiftSeq ξ (n : ℤ)) '' DZ)
      (canonId (shiftSeq ξ (n : ℤ)) '' S)
      (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i₀)) = some c0 := by
    rw [eH]
    exact planeSubBall_exists hV _ _ ⟨i₀, hr, rfl⟩
  rw [hc0] at eG
  have h' : ballOfSub (shiftSeq ξ (n : ℤ)) (canonId (shiftSeq ξ (n : ℤ)) '' DZ)
      (canonId (shiftSeq ξ (n : ℤ)) '' S)
      (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i₀)) = some (c0.mirror).mirror := by
    rw [LocalMap.mirror_mirror]; exact hc0
  have := exists_mirrorRestrPartIso_of_ballOfSub_eq eG h' R
  rw [hatEdgeId_lam, canonId_lam]
  filter_upwards [this] with k hk
  filter_upwards [hk] with k' hk'
  obtain ⟨f, hf, -⟩ := hk'
  exact ⟨f, hf⟩

/-- **The mirror class identity for corresponding finite edge sets inside corresponding sides.** -/
theorem mirror_class_core (M : QMirror ξ η n n' I.tm) (hV : VertexExh ξ) (hVη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror)
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (I.tm j))
    (htm' : ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (I.tm.symm j))
    (hGξ : ZlGoodSeq (shiftSeq ξ (n : ℤ))) (hGη : ZlGoodSeq (shiftSeq η 0))
    {DZ DZ' : Set ℕ}
    (hDZ : ∀ e ∈ DZ, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e)
    (hDZ' : ∀ e ∈ DZ', IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e)
    (hD : SetCorr ξ η n n' I.tm DZ DZ') {i₀ i₀' : ℕ}
    (hr : lamId (Zhat (shiftSeq ξ (n : ℤ))) i₀ ∈ DZ) (hr' : lamId (Zhat (shiftSeq η (n' : ℤ))) i₀' ∈ DZ')
    (ht₀ : I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i₀ : ℕ)) =
      (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i₀' : ℕ))
    {EG EZ : Set ℕ} (hEZ : ∀ e ∈ EZ, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e)
    (hmir : ∀ e e', EdgeCorr ξ η n n' I.tm e e' → (e ∈ EZ ↔ hatEdgeId η n' e' ∈ EG))
    (hEGsub : EG ⊆ hatEdgeId η n' '' DZ') {r : ℕ}
    (hreachG : ∀ᶠ K in atTop, ∀ e0 ∈ EG, ∃ d, SideReachId (stageN (shiftSeq η 0) K) (hatEdgeId η n' '' DZ') ∅
      (2 * hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀')) r d ∧ d / 2 = e0)
    {aZ aZ' : ℕ} (ha : EdgeCorr ξ η n n' I.tm aZ aZ') (haG : hatEdgeId η n' aZ' ∈ EG) :
    MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ (n : ℤ)) k)
        (canonId (shiftSeq ξ (n : ℤ)) '' EZ) ∅ (2 * canonId (shiftSeq ξ (n : ℤ)) aZ + 1) M)) =
      (MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq η 0) k) EG ∅
        (2 * hatEdgeId η n' aZ') M))).map MapWM.mirror := by
  classical
  -- the quadrant edges of `E_G`
  have hactOf : ∀ {e e' : ℕ}, EdgeCorr ξ η n n' I.tm e e' →
      IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e ∧ IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e' := by
    rintro e e' ⟨i, i', rfl, rfl, -⟩
    exact ⟨⟨i, rfl⟩, ⟨i', rfl⟩⟩
  have hcorrOf : ∀ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e → ∃ e', EdgeCorr ξ η n n' I.tm e e' := by
    rintro e ⟨i, rfl⟩
    obtain ⟨i', hi'⟩ := edgeCorr_exists M i
    exact ⟨_, i, i', rfl, rfl, hi'⟩
  set EZ' : Set ℕ := {e' | IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e' ∧ hatEdgeId η n' e' ∈ EG} with hEZ'def
  have hEG : EG = hatEdgeId η n' '' EZ' := by
    ext e
    constructor
    · intro he
      obtain ⟨e', he', rfl⟩ := hEGsub he
      exact ⟨e', ⟨hDZ' e' he', he⟩, rfl⟩
    · rintro ⟨e', ⟨-, h⟩, rfl⟩
      exact h
  have hEZ' : ∀ e ∈ EZ', IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e := fun e he => he.1
  have hEc : SetCorr ξ η n n' I.tm EZ EZ' := fun e e' hc =>
    ⟨fun h => ⟨(hactOf hc).2, (hmir e e' hc).1 h⟩, fun h => (hmir e e' hc).2 h.2⟩
  have hsing : ∀ {b b' : ℕ}, EdgeCorr ξ η n n' I.tm b b' → SetCorr ξ η n n' I.tm {b} {b'} := by
    intro b b' hb e e' hc
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact EdgeCorr.right_unique M hc hb
    · rintro rfl; exact EdgeCorr.left_unique M hc hb
  have hEZsub : EZ ⊆ DZ := by
    intro e he
    obtain ⟨e', hc⟩ := hcorrOf e (hEZ e he)
    obtain ⟨e'', he'', hee⟩ := hEGsub ((hmir e e' hc).1 he)
    have : e'' = e' := hatEdgeId_inj η n' M.hc' (hDZ' e'' he'') (hactOf hc).2 hee
    exact (hD e e' hc).2 (this ▸ he'')
  -- finiteness
  have hfinG : EG.Finite := by
    obtain ⟨K₀, hK₀⟩ := hreachG.exists
    refine (Set.finite_Iio (stageN (shiftSeq η 0) K₀).E.length).subset (fun e he => ?_)
    obtain ⟨d, hd, hde⟩ := hK₀ e he
    have := hd.lt.1
    show e < _
    omega
  have hfinZ : EZ.Finite := by
    let g : ℕ → ℕ := fun e => if h : ∃ e', EdgeCorr ξ η n n' I.tm e e' then hatEdgeId η n' h.choose else 0
    have hg : ∀ e ∈ EZ, ∃ e', EdgeCorr ξ η n n' I.tm e e' ∧ g e = hatEdgeId η n' e' := by
      intro e he
      have h := hcorrOf e (hEZ e he)
      exact ⟨h.choose, h.choose_spec, by simp only [g, dif_pos h]⟩
    refine Set.Finite.of_finite_image (f := g) (hfinG.subset ?_) ?_
    · rintro _ ⟨e, he, rfl⟩
      obtain ⟨e', hc, hge⟩ := hg e he
      rw [hge]
      exact (hmir e e' hc).1 he
    · intro e he e₂ he₂ hgg
      obtain ⟨e', hc, hge⟩ := hg e he
      obtain ⟨e₂', hc₂, hge₂⟩ := hg e₂ he₂
      rw [hge, hge₂] at hgg
      have := hatEdgeId_inj η n' M.hc' (hactOf hc).2 (hactOf hc₂).2 hgg
      exact EdgeCorr.left_unique M hc (this ▸ hc₂)
  have hactGE : ∀ e ∈ EG, IsActiveEdge (shiftSeq η 0) e := by
    intro e he
    obtain ⟨e', he', rfl⟩ := hEGsub he
    obtain ⟨i, rfl⟩ := hDZ' e' he'
    rw [hatEdgeId_lam]
    exact ⟨_, rfl⟩
  have hactHE : ∀ e ∈ canonId (shiftSeq ξ (n : ℤ)) '' EZ, IsActiveEdge (shiftSeq ξ (n : ℤ)) e := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨i, rfl⟩ := hEZ e he
    rw [canonId_lam]
    exact ⟨_, rfl⟩
  have presG := eventually_present (shiftSeq η 0) hfinG hactGE
  have presH := eventually_present (shiftSeq ξ (n : ℤ)) (hfinZ.image _) hactHE
  -- the isomorphisms
  have hempty : SetCorr ξ η n n' I.tm ∅ ∅ := setCorr_empty
  have hiso0 := flag_iso M hV hVη h1 h2 htm htm' hGξ hGη hDZ hDZ' (S := ∅) (S' := ∅)
    (fun e he => absurd he (Set.notMem_empty e)) (fun e he => absurd he (Set.notMem_empty e)) hD hempty hr hr'
    ht₀ (r + 1)
  simp only [Set.image_empty] at hiso0
  have hisoE := flag_iso M hV hVη h1 h2 htm htm' hGξ hGη hDZ hDZ' hEZ hEZ' hD hEc hr hr' ht₀ (r + 1)
  rw [← hEG] at hisoE
  have hisoS : ∀ {b b' : ℕ}, EdgeCorr ξ η n n' I.tm b b' → ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ∃ f : ℕ → ℕ,
      MirrorRestrPartIso (r + 1) (stageN (shiftSeq η 0) k) (stageN (shiftSeq ξ (n : ℤ)) k')
        (hatEdgeId η n' '' DZ') {hatEdgeId η n' b'}
        (canonId (shiftSeq ξ (n : ℤ)) '' DZ) {canonId (shiftSeq ξ (n : ℤ)) b}
        (2 * hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀'))
        (2 * canonId (shiftSeq ξ (n : ℤ)) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i₀)) f := by
    intro b b' hb
    have := flag_iso M hV hVη h1 h2 htm htm' hGξ hGη hDZ hDZ' (S := {b}) (S' := {b'})
      (fun e he => by rw [Set.mem_singleton_iff.1 he]; exact (hactOf hb).1)
      (fun e he => by rw [Set.mem_singleton_iff.1 he]; exact (hactOf hb).2) hD (hsing hb) hr hr' ht₀ (r + 1)
    simpa only [Set.image_singleton] using this
  have hisoA := hisoS ha
  -- `hreach'`
  have hreachH : ∀ᶠ k' in atTop, ∀ e0 ∈ canonId (shiftSeq ξ (n : ℤ)) '' EZ, ∃ d,
      SideReachId (stageN (shiftSeq ξ (n : ℤ)) k') (canonId (shiftSeq ξ (n : ℤ)) '' DZ) ∅
        (2 * canonId (shiftSeq ξ (n : ℤ)) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i₀)) r d ∧ d / 2 = e0 := by
    have hall : ∀ᶠ k in atTop, ∀ b ∈ EZ, ∀ᶠ k' in atTop, ∀ b', EdgeCorr ξ η n n' I.tm b b' → ∃ f : ℕ → ℕ,
        MirrorRestrPartIso (r + 1) (stageN (shiftSeq η 0) k) (stageN (shiftSeq ξ (n : ℤ)) k')
          (hatEdgeId η n' '' DZ') {hatEdgeId η n' b'}
          (canonId (shiftSeq ξ (n : ℤ)) '' DZ) {canonId (shiftSeq ξ (n : ℤ)) b}
          (2 * hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀'))
          (2 * canonId (shiftSeq ξ (n : ℤ)) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i₀)) f := by
      refine (Filter.eventually_all_finite hfinZ).2 (fun b hb => ?_)
      obtain ⟨b', hbb⟩ := hcorrOf b (hEZ b hb)
      filter_upwards [hisoS hbb] with k hk
      filter_upwards [hk] with k' hk' b'' hbb''
      rw [EdgeCorr.right_unique M hbb'' hbb]
      exact hk'
    obtain ⟨k₀, hk₀all, hk₀0, hk₀p, hk₀r⟩ := (hall.and (hiso0.and (presG.and hreachG))).exists
    have hall' := (Filter.eventually_all_finite hfinZ).2 hk₀all
    filter_upwards [hall', hk₀0] with k' hk' hk'0
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨b', hbb⟩ := hcorrOf b (hEZ b hb)
    obtain ⟨f₂, hf₂⟩ := hk' b hb b' hbb
    obtain ⟨f₀, hf₀⟩ := hk'0
    have hbG : hatEdgeId η n' b' ∈ EG := (hmir b b' hbb).1 hb
    obtain ⟨d, hd, hde⟩ := hk₀r _ hbG
    have hdR : SideReachId (stageN (shiftSeq η 0) k₀) (hatEdgeId η n' '' DZ') ∅
        (2 * hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀')) (r + 1) d := hd.mono (by omega)
    obtain ⟨he, -⟩ := mirrorRestr_edge_eq hf₀ hf₂ (hk₀p _ hbG) hdR hde
    exact ⟨f₀ d, mirrorRestr_maps_reach hf₀ (by omega) hd, he⟩
  -- `hiso`
  have hiso : ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ∃ f : ℕ → ℕ,
      MirrorRestrPartIso (r + 1) (stageN (shiftSeq η 0) k) (stageN (shiftSeq ξ (n : ℤ)) k')
        (hatEdgeId η n' '' DZ') ∅ (canonId (shiftSeq ξ (n : ℤ)) '' DZ) ∅
        (2 * hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀'))
        (2 * canonId (shiftSeq ξ (n : ℤ)) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i₀)) f ∧
      (∀ d, SideReachId (stageN (shiftSeq η 0) k) (hatEdgeId η n' '' DZ') ∅
          (2 * hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀')) (r + 1) d →
        (d / 2 ∈ EG ↔ f d / 2 ∈ canonId (shiftSeq ξ (n : ℤ)) '' EZ)) ∧
      SideReachId (stageN (shiftSeq η 0) k) (hatEdgeId η n' '' DZ') ∅
        (2 * hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀')) (r + 1) (2 * hatEdgeId η n' aZ') ∧
      f (2 * hatEdgeId η n' aZ') = 2 * canonId (shiftSeq ξ (n : ℤ)) aZ := by
    filter_upwards [hiso0, hisoE, hisoA, presG, hreachG] with k h0 hE hA hpG hrG
    filter_upwards [h0, hE, hA, presH] with k' h0' hE' hA' hpH
    obtain ⟨f₀, hf₀⟩ := h0'
    obtain ⟨f₁, hf₁⟩ := hE'
    obtain ⟨f₂, hf₂⟩ := hA'
    have hoR : SideReachId (stageN (shiftSeq η 0) k) (hatEdgeId η n' '' DZ') ∅
        (2 * hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀')) (r + 1) (2 * hatEdgeId η n' aZ') := by
      obtain ⟨d, hd, hde⟩ := hrG _ haG
      rcases dart_div_eq (show d / 2 = (2 * hatEdgeId η n' aZ') / 2 by omega) with h | h
      · rw [← h]; exact hd.mono (by omega)
      · have h2 : 2 * hatEdgeId η n' aZ' = d ^^^ 1 := by rw [h, xor1_xor1]
        rw [h2]; exact hd.xor
    refine ⟨f₀, hf₀, fun d hd => mirrorRestr_mem_iff hf₀ hf₁ hpG hpH hd, hoR, ?_⟩
    obtain ⟨he, hpar⟩ := mirrorRestr_edge_eq hf₀ hf₂ (hpG _ haG) hoR (by omega)
    omega
  have key := ofRel_ksubDM_mirror_congr (ζ := shiftSeq η 0) (ζ' := shiftSeq ξ (n : ℤ))
    (D0 := hatEdgeId η n' '' DZ') (D0' := canonId (shiftSeq ξ (n : ℤ)) '' DZ) (E := EG)
    (E' := canonId (shiftSeq ξ (n : ℤ)) '' EZ)
    (e := hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i₀'))
    (e' := canonId (shiftSeq ξ (n : ℤ)) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i₀))
    (o := 2 * hatEdgeId η n' aZ') (o' := 2 * canonId (shiftSeq ξ (n : ℤ)) aZ) (r := r) (R := r + 1)
    le_rfl hEGsub (Set.image_mono hEZsub) hreachG hreachH hiso
  rw [xor1_even] at key
  exact key

end Core

end BipolarBusemann.Internal.Section4

end
