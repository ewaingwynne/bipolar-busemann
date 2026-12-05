module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SideMirrorFace
public import BipolarBusemann.Internal.Section4.SideMirrorMain

/-!
# `SideMirror`: transport of faces, regions and closed sides between mirrored quadrants (S3)

Setting: `ξ, η : ℤ → Step`, `n, n' : ℕ`, `ẑ = Zhat (shiftSeq ξ n)`, `ẑ' = Zhat (shiftSeq η n')`, and a time bijection
`tm : ℤ ≃ ℤ`.

* `QMirror ξ η n n' tm`: the deterministic context: comparison contexts and good quadrant walks on both sides,
  `tm '' hatEdges ξ n = hatEdges η n'`, and the plane face correspondence in both directions (`faceSide_mirror`,
  `faceSide_mirror_symm`).  `QMirror.symm` swaps the roles; `ae_qMirror` is its non-vacuity at `τ₁`, `τ̄₁`.
* `EdgeCorr`: two edge ids of `M(ẑ)`, `M(ẑ')` with mirrored plane times; `FaceImg`: mirrored plane faces.
* `quad_side_mirror` (K): a face of `M(ẑ)` on the side `s` of an edge is carried to a face of `M(ẑ')` on the side
  `!s` of the mirrored edge.
* `betweenFaces_mirror` (T): `BetweenFacesHalf ẑ P B c` is carried into `BetweenFacesHalf ẑ' P' B' (!c)`.
* `sideEdges_mirror`: `SideEdgesHalf ẑ P side` is carried into `SideEdgesHalf ẑ' P' (!side)`.
* `sideTimes_mirror_of_geod`: the conclusion of `SideTimesMirror` from an edge-by-edge correspondence of the
  two q-most geodesics; `GeodMirror` (S2) and `sideTimesMirror_of_geodMirror`, `sideMirror_of_geodMirror`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory Relation BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- The deterministic context of the mirror transport between the quadrants `M̂_{n,∞}(ξ)` and `M̂_{n',∞}(η)`. -/
structure QMirror (ξ η : ℤ → Step) (n n' : ℕ) (tm : ℤ ≃ ℤ) : Prop where
  hc : CmpCtx ξ n
  hc' : CmpCtx η n'
  hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))
  hg' : BeadGood (Zhat (shiftSeq η (n' : ℤ)))
  geo : tm '' hatEdges ξ (n : ℤ) = hatEdges η (n' : ℤ)
  face : ∀ {t t' : ℤ} {σ σ' : Bool} {i i' : ℤ}, faceSidePlane ξ t σ = some i →
    faceSidePlane ξ t' σ' = some i' → ∃ k k' : ℤ, faceSidePlane η (tm t) (!σ) = some k ∧
      faceSidePlane η (tm t') (!σ') = some k' ∧ (i = i' ↔ k = k')
  face' : ∀ {s s' : ℤ} {τ τ' : Bool} {k k' : ℤ}, faceSidePlane η s τ = some k →
    faceSidePlane η s' τ' = some k' → ∃ i i' : ℤ, faceSidePlane ξ (tm.symm s) (!τ) = some i ∧
      faceSidePlane ξ (tm.symm s') (!τ') = some i' ∧ (k = k' ↔ i = i')

theorem QMirror.symm {ξ η : ℤ → Step} {n n' : ℕ} {tm : ℤ ≃ ℤ} (M : QMirror ξ η n n' tm) :
    QMirror η ξ n' n tm.symm where
  hc := M.hc'
  hc' := M.hc
  hg := M.hg'
  hg' := M.hg
  geo := by rw [← M.geo, Equiv.symm_image_image]
  face := M.face'
  face' := M.face

/-- **Non-vacuity of `QMirror`**: almost surely, at `τ₁(ξ)` and `τ₁(Ψ ξ)`, for every mirror plane isomorphism
with window data. -/
theorem ae_qMirror (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (x : LocalMap) (I : MirrorPlaneIso ξ (Transport.Psi ξ)),
      ballOfPlane ξ 0 = some x → ballOfPlane (Transport.Psi ξ) 0 = some x.mirror →
      (∀ (j : ℤ) (σ : Bool), TmData ξ (Transport.Psi ξ) j σ (I.tm j)) →
      (∀ (j : ℤ) (σ : Bool), TmData (Transport.Psi ξ) ξ j σ (I.tm.symm j)) →
      QMirror ξ (Transport.Psi ξ) (tauN ξ) (tauN (Transport.Psi ξ)) I.tm := by
  have tr : ∀ {p : (ℤ → Step) → Prop}, (∀ᵐ η ∂W.dual.lawZ, p η) → ∀ᵐ ξ ∂W.lawZ, p (Transport.Psi ξ) :=
    fun h => ae_of_ae_map (Transport.aemeasurable_Psi W) (by rw [Transport.coup_law]; exact h)
  filter_upwards [ae_vertexExh W, tr (ae_vertexExh W.dual), cmpCtx_ae W, tr (cmpCtx_ae W.dual),
    ae_beadGood_hat_tau W, tr (ae_beadGood_hat_tau W.dual), ae_planeReg W, ae_planeReg_psi W,
    ae_tauK_isSome W, tr (ae_tauK_isSome W.dual)]
    with ξ hV hVΨ hcmp hcmp' hbg hbg' hR hR' hτ hτ' x I h1 h2 htm htm'
  obtain ⟨n, hn⟩ := hτ 1
  obtain ⟨n', hn'⟩ := hτ' 1
  have hgeo := geo_quad hR hR' I (by rw [hn]; rfl) (by rw [hn']; rfl)
  rw [tau1Z_eq_tauN, tau1Z_eq_tauN] at hgeo
  rw [tauN_of_tauK hn, tauN_of_tauK hn'] at hgeo ⊢
  exact ⟨hcmp 1 n hn, hcmp' 1 n' hn', hbg 1 n hn, hbg' 1 n' hn', hgeo,
    fun hp hq => faceSide_mirror hV hVΨ h1 h2 (tm := I.tm) htm hp hq,
    fun hp hq => faceSide_mirror_symm hV hVΨ h1 h2 htm' hp hq⟩

section Dict

variable {ξ : ℤ → Step} {n : ℕ}

theorem quadTime_some_idx {e : ℕ} {t : ℤ} (h : quadTime ξ n e = some t) :
    ∃ i : ℕ, e = lamId (Zhat (shiftSeq ξ (n : ℤ))) i ∧ t = (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ) := by
  by_cases hex : ∃ j : ℕ, lamId (Zhat (shiftSeq ξ (n : ℤ))) j = e
  · obtain ⟨i, rfl⟩ := hex
    rw [quadTime_lamId] at h
    exact ⟨i, rfl, (Option.some.inj h).symm⟩
  · unfold quadTime at h
    simp only [hex, ↓reduceDIte] at h
    exact absurd h (by simp)

theorem quadIdx_time_mem (hc : CmpCtx ξ n) (i : ℕ) :
    (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ) ∈ hatEdges ξ (n : ℤ) :=
  (hc.hlink _).1 (canon_lam_S1c hc.hL hc.hR i)

theorem quadIdx_of_mem (hc : CmpCtx ξ n) {t : ℤ} (ht : t ∈ hatEdges ξ (n : ℤ)) :
    ∃ i : ℕ, t = (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ) := by
  have h1 : (n : ℤ) ≤ t := ht.1
  have h2 : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
  obtain ⟨j, hj⟩ := exists_hatIdx hc (t := t.toNat) (by omega) (by rw [h2]; exact ht)
  exact ⟨j, by omega⟩

end Dict

/-- Two edge ids of `M(ẑ)` and `M(ẑ')` with mirrored plane times. -/
def EdgeCorr (ξ η : ℤ → Step) (n n' : ℕ) (tm : ℤ ≃ ℤ) (e e' : ℕ) : Prop :=
  ∃ i i' : ℕ, e = lamId (Zhat (shiftSeq ξ (n : ℤ))) i ∧ e' = lamId (Zhat (shiftSeq η (n' : ℤ))) i' ∧
    tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) = (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i' : ℕ)

/-- The plane face `k` of `η` is the mirror image of the plane face `j` of `ξ`. -/
def FaceImg (ξ η : ℤ → Step) (tm : ℤ ≃ ℤ) (j k : ℤ) : Prop :=
  ∃ (t : ℤ) (σ : Bool), faceSidePlane ξ t σ = some j ∧ faceSidePlane η (tm t) (!σ) = some k

section Mirror

variable {ξ η : ℤ → Step} {n n' : ℕ} {tm : ℤ ≃ ℤ}

theorem EdgeCorr.symm {e e' : ℕ} (h : EdgeCorr ξ η n n' tm e e') : EdgeCorr η ξ n' n tm.symm e' e := by
  obtain ⟨i, i', h1, h2, h3⟩ := h
  exact ⟨i', i, h2, h1, by rw [← h3, Equiv.symm_apply_apply]⟩

theorem EdgeCorr.right_unique (M : QMirror ξ η n n' tm) {e e₁ e₂ : ℕ} (h1 : EdgeCorr ξ η n n' tm e e₁)
    (h2 : EdgeCorr ξ η n n' tm e e₂) : e₁ = e₂ := by
  obtain ⟨i, i', rfl, rfl, h3⟩ := h1
  obtain ⟨j, j', hj, rfl, h4⟩ := h2
  obtain rfl := KState.lamId_inj _ hj
  rw [h3] at h4
  rw [canon_jdict_inj M.hc'.hL M.hc'.hR (show jdict (shiftSeq η (n' : ℤ)) i' = jdict (shiftSeq η (n' : ℤ)) j' by
    omega)]

theorem EdgeCorr.left_unique (M : QMirror ξ η n n' tm) {e₁ e₂ e' : ℕ} (h1 : EdgeCorr ξ η n n' tm e₁ e')
    (h2 : EdgeCorr ξ η n n' tm e₂ e') : e₁ = e₂ :=
  EdgeCorr.right_unique M.symm h1.symm h2.symm

theorem edgeCorr_exists (M : QMirror ξ η n n' tm) (i : ℕ) :
    ∃ i' : ℕ, tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) =
      (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i' : ℕ) :=
  quadIdx_of_mem M.hc' (by rw [← M.geo]; exact ⟨_, quadIdx_time_mem M.hc i, rfl⟩)

theorem faceImg_unique (M : QMirror ξ η n n' tm) {j k k₂ : ℤ} (h1 : FaceImg ξ η tm j k)
    (h2 : FaceImg ξ η tm j k₂) : k = k₂ := by
  obtain ⟨t, σ, a1, a2⟩ := h1
  obtain ⟨t₂, σ₂, b1, b2⟩ := h2
  obtain ⟨c, c', hc1, hc2, hiff⟩ := M.face a1 b1
  rw [a2] at hc1
  rw [b2] at hc2
  rw [Option.some.inj hc1, Option.some.inj hc2]
  exact hiff.1 rfl

/-- **(K) Mirror of an edge side.**  A face of `M(ẑ)` on the side `s` of `λ̂_i` is carried to a face of `M(ẑ')`
on the side `!s` of the mirrored edge. -/
theorem quad_side_mirror (M : QMirror ξ η n n' tm) {i F : ℕ} {s : Bool}
    (h : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) s = some F) :
    ∃ j i' j' : ℕ, F = lamId (Zhat (shiftSeq ξ (n : ℤ))) j ∧
      tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) = (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i' : ℕ) ∧
      faceSideHalf (Zhat (shiftSeq η (n' : ℤ))) (lamId (Zhat (shiftSeq η (n' : ℤ))) i') (!s) =
        some (lamId (Zhat (shiftSeq η (n' : ℤ))) j') ∧
      FaceImg ξ η tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ))
        ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) j' : ℕ)) := by
  obtain ⟨j, rfl, hj1, hp⟩ := quad_face_plane M.hc h
  obtain ⟨k, -, hk, -, -⟩ := M.face hp hp
  have hkk := plane_face_self hk
  obtain ⟨i₁, i₂, hi₁, hi₂, hiff⟩ := M.face' hkk hk
  simp only [Equiv.symm_apply_apply, Bool.not_not] at hi₂
  rw [hp] at hi₂
  have hi₁' : faceSidePlane ξ (tm.symm k) false = some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) := by
    have e : i₁ = i₂ := hiff.1 rfl
    rw [e, ← Option.some.inj hi₂] at hi₁
    exact hi₁
  obtain ⟨i₀, hi₀, -⟩ := quad_face_full M.hc M.hg h hi₁'
  have hkE : k ∈ hatEdges η (n' : ℤ) := by
    rw [← M.geo]
    exact ⟨tm.symm k, by rw [hi₀]; exact quadIdx_time_mem M.hc i₀, by simp⟩
  obtain ⟨j', hj'⟩ := quadIdx_of_mem M.hc' hkE
  have hj'1 : 1 ≤ j' := by
    by_contra h0
    have hj0 : j' = 0 := by omega
    have hkn : k = (n' : ℤ) := by rw [hj', hj0]; simp [jdict]
    have hself := plane_face_self hp
    obtain ⟨k2, k2', hk2, hk2', hiff2⟩ := M.face hself hp
    rw [hk] at hk2'
    have e : k2 = k := (hiff2.1 rfl).trans (Option.some.inj hk2').symm
    rw [e] at hk2
    have hlt := plane_left_lt hk2
    have hmem : tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) ∈ hatEdges η (n' : ℤ) := by
      rw [← M.geo]; exact ⟨_, quadIdx_time_mem M.hc j, rfl⟩
    have := hmem.1
    omega
  rw [hj'] at hk
  have h0' := quad_face_self hj'1 hk
  obtain ⟨i', hi', hside⟩ := quad_face_full M.hc' M.hg' h0' hk
  exact ⟨j, i', j', rfl, hi', hside, ⟨_, s, hp, hk⟩⟩

/-- `P` and `P'` are sets of edge ids of `M(ẑ)`, `M(ẑ')` that correspond under the mirror. -/
def SetCorr (ξ η : ℤ → Step) (n n' : ℕ) (tm : ℤ ≃ ℤ) (P P' : Set ℕ) : Prop :=
  ∀ e e', EdgeCorr ξ η n n' tm e e' → (e ∈ P ↔ e' ∈ P')

theorem SetCorr.symm {P P' : Set ℕ} (h : SetCorr ξ η n n' tm P P') : SetCorr η ξ n' n tm.symm P' P :=
  fun e' e hc => (h e e' (by simpa using hc.symm)).symm

theorem setCorr_empty : SetCorr ξ η n n' tm ∅ ∅ := fun _ _ _ => Iff.rfl

theorem SetCorr.union {P P' B B' : Set ℕ} (hP : SetCorr ξ η n n' tm P P') (hB : SetCorr ξ η n n' tm B B') :
    SetCorr ξ η n n' tm (P ∪ B) (P' ∪ B') :=
  fun e e' hc => or_congr (hP e e' hc) (hB e e' hc)

/-- **(T) Mirror of a region.** -/
theorem betweenFaces_mirror (M : QMirror ξ η n n' tm) {P P' B B' : Set ℕ}
    (hP : SetCorr ξ η n n' tm P P') (hB : SetCorr ξ η n n' tm B B') {c : Bool} {f : ℕ}
    (hf : f ∈ BetweenFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) P B c) :
    ∃ j j' : ℕ, f = lamId (Zhat (shiftSeq ξ (n : ℤ))) j ∧
      FaceImg ξ η tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ))
        ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) j' : ℕ)) ∧
      lamId (Zhat (shiftSeq η (n' : ℤ))) j' ∈ BetweenFacesHalf (Zhat (shiftSeq η (n' : ℤ))) P' B' (!c) := by
  obtain ⟨e, heP, heB, f₀, hf₀, hr⟩ := hf
  obtain ⟨i, rfl⟩ := bdLeak_quad_active M.hg hf₀
  obtain ⟨j0, i', j0', rfl, hi', hs', himg0⟩ := quad_side_mirror M hf₀
  have hcorr : EdgeCorr ξ η n n' tm (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)
      (lamId (Zhat (shiftSeq η (n' : ℤ))) i') := ⟨i, i', rfl, rfl, hi'⟩
  have heP' := (hP _ _ hcorr).1 heP
  have heB' : lamId (Zhat (shiftSeq η (n' : ℤ))) i' ∉ B' := fun h => heB ((hB _ _ hcorr).2 h)
  have hPB := hP.union hB
  have main : ∃ j j' : ℕ, f = lamId (Zhat (shiftSeq ξ (n : ℤ))) j ∧
      FaceImg ξ η tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ))
        ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) j' : ℕ)) ∧
      ReflTransGen (fun a b => FaceAdjHalf (Zhat (shiftSeq η (n' : ℤ))) (P' ∪ B') a b ∨
        FaceAdjHalf (Zhat (shiftSeq η (n' : ℤ))) (P' ∪ B') b a)
        (lamId (Zhat (shiftSeq η (n' : ℤ))) j0') (lamId (Zhat (shiftSeq η (n' : ℤ))) j') := by
    induction hr with
    | refl => exact ⟨j0, j0', rfl, himg0, ReflTransGen.refl⟩
    | @tail b c₁ _ hstep ih =>
      obtain ⟨jb, jb', rfl, himgb, hrb⟩ := ih
      have key : ∀ (e'' : ℕ) (σ : Bool), e'' ∉ P ∪ B →
          faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e'' σ = some (lamId (Zhat (shiftSeq ξ (n : ℤ))) jb) →
          faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e'' (!σ) = some c₁ →
          ∃ (jc jc' e₁' : ℕ), c₁ = lamId (Zhat (shiftSeq ξ (n : ℤ))) jc ∧
            FaceImg ξ η tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) jc : ℕ))
              ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) jc' : ℕ)) ∧ e₁' ∉ P' ∪ B' ∧
            faceSideHalf (Zhat (shiftSeq η (n' : ℤ))) e₁' (!σ) =
              some (lamId (Zhat (shiftSeq η (n' : ℤ))) jb') ∧
            faceSideHalf (Zhat (shiftSeq η (n' : ℤ))) e₁' σ =
              some (lamId (Zhat (shiftSeq η (n' : ℤ))) jc') := by
        intro e'' σ hn h1 h2
        obtain ⟨i₂, rfl⟩ := bdLeak_quad_active M.hg h1
        obtain ⟨j1, i1', j1', hj1, ht1, hs1, him1⟩ := quad_side_mirror M h1
        obtain rfl := KState.lamId_inj _ hj1
        obtain ⟨jc, i2', jc', rfl, ht2, hs2, him2⟩ := quad_side_mirror M h2
        have e1 : jdict (shiftSeq η (n' : ℤ)) j1' = jdict (shiftSeq η (n' : ℤ)) jb' := by
          have := faceImg_unique M him1 himgb
          omega
        have e2 : jdict (shiftSeq η (n' : ℤ)) i2' = jdict (shiftSeq η (n' : ℤ)) i1' := by
          rw [ht1] at ht2
          omega
        rw [canon_jdict_inj M.hc'.hL M.hc'.hR e1] at hs1
        rw [canon_jdict_inj M.hc'.hL M.hc'.hR e2, Bool.not_not] at hs2
        refine ⟨jc, jc', _, rfl, him2, ?_, hs1, hs2⟩
        intro hmem
        exact hn ((hPB _ _ ⟨i₂, i1', rfl, rfl, ht1⟩).2 hmem)
      rcases hstep with ⟨e'', hn, h1, h2⟩ | ⟨e'', hn, h1, h2⟩
      · obtain ⟨jc, jc', e₁', rfl, him, hn', hb', hc'⟩ := key e'' false hn h1 h2
        exact ⟨jc, jc', rfl, him, hrb.tail (Or.inr ⟨e₁', hn', hc', hb'⟩)⟩
      · obtain ⟨jc, jc', e₁', rfl, him, hn', hb', hc'⟩ := key e'' true hn h2 h1
        exact ⟨jc, jc', rfl, him, hrb.tail (Or.inl ⟨e₁', hn', hb', hc'⟩)⟩
  obtain ⟨j, j', rfl, hi, hrr⟩ := main
  exact ⟨j, j', rfl, hi, ⟨_, heP', heB', _, hs', hrr⟩⟩

theorem sideFaces_eq_between (ζ : ℕ → Step) (P : Set ℕ) (side : Bool) :
    (if side then LeftFacesHalf ζ P else RightFacesHalf ζ P) = BetweenFacesHalf ζ P ∅ side := by
  cases side <;> simp [LeftFacesHalf, RightFacesHalf, BetweenFacesHalf]

/-- **Mirror of a closed side.** -/
theorem sideEdges_mirror (M : QMirror ξ η n n' tm) {P P' : Set ℕ} (hP : SetCorr ξ η n n' tm P P')
    {side : Bool} {e e' : ℕ} (hcorr : EdgeCorr ξ η n n' tm e e')
    (he : e ∈ SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) P side) :
    e' ∈ SideEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) P' (!side) := by
  rcases he with he | ⟨f, hf, hs⟩
  · exact Or.inl ((hP _ _ hcorr).1 he)
  · rw [sideFaces_eq_between] at hf
    obtain ⟨j, j', rfl, himg, hf'⟩ := betweenFaces_mirror M hP setCorr_empty hf
    rw [← sideFaces_eq_between] at hf'
    obtain ⟨i, i', rfl, rfl, ht⟩ := hcorr
    have key : ∀ σ : Bool, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) σ =
        some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) →
        faceSideHalf (Zhat (shiftSeq η (n' : ℤ))) (lamId (Zhat (shiftSeq η (n' : ℤ))) i') (!σ) =
          some (lamId (Zhat (shiftSeq η (n' : ℤ))) j') := by
      intro σ h
      obtain ⟨j2, i2', j2', hj2, ht2, hs2, him2⟩ := quad_side_mirror M h
      obtain rfl := KState.lamId_inj _ hj2
      have e1 : jdict (shiftSeq η (n' : ℤ)) j2' = jdict (shiftSeq η (n' : ℤ)) j' := by
        have := faceImg_unique M him2 himg
        omega
      have e2 : jdict (shiftSeq η (n' : ℤ)) i2' = jdict (shiftSeq η (n' : ℤ)) i' := by
        rw [ht] at ht2
        omega
      rw [canon_jdict_inj M.hc'.hL M.hc'.hR e1, canon_jdict_inj M.hc'.hL M.hc'.hR e2] at hs2
      exact hs2
    refine Or.inr ⟨_, hf', ?_⟩
    rcases hs with hs | hs
    · exact Or.inr (key false hs)
    · exact Or.inl (key true hs)

/-- **The side times and the root are mirrored, given an edge-by-edge correspondence of the geodesics.** -/
theorem sideTimes_mirror_of_geod (M : QMirror ξ η n n' tm) {left : Bool} {X : XDPKind} {p p' : ℕ → ℕ}
    (hp : qGeod left X (Zhat (shiftSeq ξ (n : ℤ))) 0 = some p)
    (hp' : qGeod (!left) X (Zhat (shiftSeq η (n' : ℤ))) 0 = some p')
    (hpp : ∀ m, EdgeCorr ξ η n n' tm (p m) (p' m)) :
    tm '' sideTimes ξ n left X true = sideTimes η n' (!left) X false ∧
      tm (sideRoot ξ n left X) = sideRoot η n' (!left) X := by
  have hP : SetCorr ξ η n n' tm (Set.range p) (Set.range p') := by
    intro e e' hc
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, EdgeCorr.right_unique M (hpp m) hc⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, EdgeCorr.left_unique M (hpp m) hc⟩
  refine ⟨?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨t, ⟨p0, hp0, e, he, hq⟩, rfl⟩
      rw [hp] at hp0
      obtain rfl := Option.some.inj hp0
      obtain ⟨i, rfl, rfl⟩ := quadTime_some_idx hq
      obtain ⟨i', hi'⟩ := edgeCorr_exists M i
      refine ⟨p', hp', lamId (Zhat (shiftSeq η (n' : ℤ))) i', ?_, ?_⟩
      · exact sideEdges_mirror M hP (side := true) ⟨i, i', rfl, rfl, hi'⟩ he
      · rw [quadTime_lamId, hi']
    · rintro ⟨p0, hp0, e', he', hq⟩
      rw [hp'] at hp0
      obtain rfl := Option.some.inj hp0
      obtain ⟨i', rfl, rfl⟩ := quadTime_some_idx hq
      obtain ⟨i, hi⟩ := edgeCorr_exists M.symm i'
      refine ⟨_, ⟨p, hp, lamId (Zhat (shiftSeq ξ (n : ℤ))) i, ?_, quadTime_lamId ξ n i⟩, ?_⟩
      · exact sideEdges_mirror M.symm hP.symm (side := false) ⟨i', i, rfl, rfl, hi⟩ he'
      · have := congrArg tm hi
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
  · obtain ⟨i, i', h1, h2, h3⟩ := hpp 0
    simp only [sideRoot, hp, hp']
    rw [h1, h2, quadTime_lamId, quadTime_lamId]
    exact h3

end Mirror

/-- **(S2) The q-most geodesics of the two quadrants correspond edge by edge** (with mirrored plane times), for
every mirror plane isomorphism with window data. -/
def GeodMirror (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ ξ ∂W.lawZ, ∀ (x : LocalMap) (I : MirrorPlaneIso ξ (Transport.Psi ξ)),
    ballOfPlane ξ 0 = some x → ballOfPlane (Transport.Psi ξ) 0 = some x.mirror →
    (∀ (j : ℤ) (σ : Bool), TmData ξ (Transport.Psi ξ) j σ (I.tm j)) →
    (∀ (j : ℤ) (σ : Bool), TmData (Transport.Psi ξ) ξ j σ (I.tm.symm j)) →
    ∃ p p' : ℕ → ℕ, qGeod left xdp (Zhat (shiftSeq ξ (tauN ξ : ℤ))) 0 = some p ∧
      qGeod (!left) xdp (Zhat (shiftSeq (Transport.Psi ξ) (tauN (Transport.Psi ξ) : ℤ))) 0 = some p' ∧
      ∀ m, ∃ t, quadTime ξ (tauN ξ) (p m) = some t ∧
        quadTime (Transport.Psi ξ) (tauN (Transport.Psi ξ)) (p' m) = some (I.tm t)

/-- **(S3) from (S2).** -/
theorem sideTimesMirror_of_geodMirror (W : Weights) (xdp : XDPKind) (left : Bool)
    (h : GeodMirror W xdp left) : SideTimesMirror W xdp left := by
  filter_upwards [ae_qMirror W, h] with ξ hM hG x I h1 h2 htm htm'
  obtain ⟨p, p', hp, hp', hpp⟩ := hG x I h1 h2 htm htm'
  refine sideTimes_mirror_of_geod (hM x I h1 h2 htm htm') hp hp' (fun m => ?_)
  obtain ⟨t, ht, ht'⟩ := hpp m
  obtain ⟨i, hi, rfl⟩ := quadTime_some_idx ht
  obtain ⟨i', hi', hti⟩ := quadTime_some_idx ht'
  exact ⟨i, i', hi, hi', hti⟩

/-- **`SideMirror` from (S2)** (conditional helper). -/
theorem sideMirror_of_geodMirror (W : Weights) (xdp : XDPKind) (left : Bool)
    (h : GeodMirror W xdp left) : SideMirror W xdp left :=
  sideMirror_of_sideTimesMirror W xdp left (sideTimesMirror_of_geodMirror W xdp left h)

end BipolarBusemann.Internal.Section4

end
