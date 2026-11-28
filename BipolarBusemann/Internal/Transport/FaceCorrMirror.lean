module

public import Mathlib
public import BipolarBusemann.Internal.Transport.FaceCorrWindow
public import BipolarBusemann.Internal.Transport.TimeMap
public import BipolarBusemann.Frozen.Infinite.faceLeftOf
public import BipolarBusemann.Frozen.Infinite.faceRightOf

/-!
# The mirror correspondence of plane faces (packet LL-T4e1, part 3)

Let `ξ` have the ball `x` and `η` the ball `x.mirror`, and let `tm` be a time map in the sense of
`TmData` (for instance the one of `exists_tm`).  The face on the left of the dart `(t, σ)` of `ξ` is the face
on the left of the dart `(tm t, !σ)` of `η` (the mirror exchanges the two sides of an edge, and the dart `d` of
`ξ` corresponds to the reverse of its image).  The main statement is `faceSide_mirror`:

* a plane face of `(t, σ)` in `ξ` gives a plane face of `(tm t, !σ)` in `η`, and
* two sides of `ξ` have the same face iff the corresponding sides of `η` have the same face.

Here `faceSidePlane ξ t false = faceLeftOf ξ t` and `faceSidePlane ξ t true = faceRightOf ξ t`, so this swaps
left and right faces.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- Two stage face times agree iff the recorded face ids agree. -/
theorem faceT_eq_iff {ξ : ℤ → Step} {a : ℤ} {k d d' : ℕ} {i i' : ℤ} (h : faceT ξ a k d = some i)
    (h' : faceT ξ a k d' = some i') :
    i = i' ↔ faceIdOfDart (stage ξ a k) d = faceIdOfDart (stage ξ a k) d' := by
  unfold faceT at h h'
  obtain ⟨f, hf, he⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f', hf', he'⟩ := Option.bind_eq_some_iff.1 h'
  have key : ∀ {f : ℕ} {i : ℤ}, (edgeTime (shiftSeq ξ a) k f).map (fun e => a + (e : ℤ)) = some i →
      ∃ j : ℕ, lamId (shiftSeq ξ a) j = f ∧ a + (j : ℤ) = i := by
    intro f i he
    cases hE : edgeTime (shiftSeq ξ a) k f with
    | none => rw [hE] at he; simp at he
    | some j =>
      rw [hE] at he
      exact ⟨j, (edgeTime_some _ hE).2, Option.some.inj he⟩
  obtain ⟨j, hlam, hji⟩ := key he
  obtain ⟨j', hlam', hji'⟩ := key he'
  rw [hf, hf']
  constructor
  · intro hii
    have : j = j' := by omega
    subst this
    rw [← hlam, ← hlam']
  · intro hff
    have hfe : f = f' := Option.some.inj hff
    have : lamId (shiftSeq ξ a) j = lamId (shiftSeq ξ a) j' := hlam.trans (hfe.trans hlam'.symm)
    have := lamId_inj _ this
    omega

/-- The plane face of the label of a stage dart, off the outer cycle, is the stage face of the dart. -/
theorem faceSidePlane_of_label (ξ : ℤ → Step) {K : ℕ} {d : ℕ} {u : ℤ} {τ : Bool}
    (hl : dartLab ξ (-(K : ℤ)) (2 * K) d = some (u, τ))
    (hno : d ∉ (stage ξ (-(K : ℤ)) (2 * K)).outerCycle) :
    faceSidePlane ξ u τ = faceT ξ (-(K : ℤ)) (2 * K) d := by
  obtain ⟨i, hik, -, hu, -⟩ := (dartLab_eq_some _ _ _ _ _ _).1 hl
  have h1 : -(K : ℤ) ≤ u := by omega
  have h2 : u ≤ K := by omega
  have hd : d = sideDart ξ (-(K : ℤ)) u τ :=
    dartLab_inj ξ (-(K : ℤ)) (2 * K) hl (dartLab_sideDart ξ h1 h2 τ)
  subst hd
  exact faceSidePlane_eq_faceT ξ h1 h2 τ hno

/-- The image of the reverse of a labelled dart in a mirror window: label, off the outer cycle, and the plane
face. -/
theorem face_label_mirror {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) {K K' R : ℕ} (hK : ξ ∈ GEv K R)
    (hK' : η ∈ GEv K' R)
    {ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage η (-(K' : ℤ)) (2 * K')).E.length)}
    (hι : PartIso (winRF ξ K).mirror (winRF η K') R ι)
    {t : ℤ} {σ : Bool} {d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)}
    (hl : dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (t, σ))
    (hc : PartIso.CycIn (winRF ξ K) R d) :
    dartLab η (-(K' : ℤ)) (2 * K') (ι ((winRF ξ K).edgeInv d)).1 = some (tm t, !σ) ∧
    (ι ((winRF ξ K).edgeInv d)).1 ∉ (stage η (-(K' : ℤ)) (2 * K')).outerCycle ∧
    faceSidePlane η (tm t) (!σ) =
      faceT η (-(K' : ℤ)) (2 * K') (ι ((winRF ξ K).edgeInv d)).1 := by
  have hep : (winRF ξ K).edgeInv d ∈ (winRF ξ K).Reach R := hc d (Equiv.Perm.SameCycle.refl _ _)
  have hlx : dartLab ξ (-(K : ℤ)) (2 * K) ((winRF ξ K).edgeInv d).1 = some (t, !σ) :=
    dartLab_xor1 _ _ _ _ hl
  obtain ⟨t'', ht''⟩ := partIso_dartLab hι (Or.inl hep) hlx
  have heq : t'' = tm t :=
    tmData_label_unique h1 h2 (htm t (!σ)) hK hK' hι hep hlx ht''
  subst heq
  have hreach : ι ((winRF ξ K).edgeInv d) ∈ (winRF η K').Reach R :=
    hι.maps_reach (by rw [RFMapOn.Reach_mirror]; exact hep)
  have hint := (GS_stage_iff η (-(K' : ℤ)) K' R).2 hK' _ hreach
  have hno := hint.not_outer rfl
  exact ⟨ht'', hno, faceSidePlane_of_label η ht'' hno⟩

/-- **The mirror correspondence of plane faces.**  If `ξ` has the ball `x`, `η` has the ball `x.mirror`, and
`tm` is a time map (`TmData` for every label), then: a face on the side `σ` of the edge `t` of `ξ` gives a face
on the side `!σ` of the edge `tm t` of `η`, and two such faces of `ξ` coincide iff the two image faces of `η`
coincide. -/
theorem faceSide_mirror {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) {t t' : ℤ} {σ σ' : Bool} {i i' : ℤ}
    (hp : faceSidePlane ξ t σ = some i) (hq : faceSidePlane ξ t' σ' = some i') :
    ∃ k k' : ℤ, faceSidePlane η (tm t) (!σ) = some k ∧ faceSidePlane η (tm t') (!σ') = some k' ∧
      (i = i' ↔ k = k') := by
  obtain ⟨r1, K1, hP⟩ := exists_face_cyc ξ hp
  obtain ⟨r2, K2, hQ⟩ := exists_face_cyc ξ hq
  obtain ⟨Kr, hKr⟩ := exists_GEv_of_vertexExh hξ (max r1 r2)
  obtain ⟨K'r, hK'r⟩ := exists_GEv_of_vertexExh hη (max r1 r2)
  set R := max r1 r2 with hR
  set K := max (max K1 K2) Kr with hKdef
  have hK : ξ ∈ GEv K R := hKr _ (le_max_right _ _)
  have hK' : η ∈ GEv K'r R := hK'r _ le_rfl
  obtain ⟨dp, hdpl, hdpno, hdpc, hdpf⟩ :=
    hP K (le_trans (le_max_left _ _) (le_max_left _ _)) R (le_max_left _ _)
  obtain ⟨dq, hdql, hdqno, hdqc, hdqf⟩ :=
    hQ K (le_trans (le_max_right _ _) (le_max_left _ _)) R (le_max_right _ _)
  obtain ⟨ι, hι⟩ := exists_window_partIso h1 h2 hK hK'
  obtain ⟨lp, nop, fp⟩ := face_label_mirror h1 h2 htm hK hK' hι hdpl hdpc
  obtain ⟨lq, noq, fq⟩ := face_label_mirror h1 h2 htm hK hK' hι hdql hdqc
  -- existence of the image faces
  have hltp := (dartLab_present _ _ _ _ lp).1
  have hltq := (dartLab_present _ _ _ _ lq).1
  obtain ⟨jp, -, hjp⟩ := faceT_isSome_of_nonouter η (-(K'r : ℤ)) (2 * K'r) hltp nop
  obtain ⟨jq, -, hjq⟩ := faceT_isSome_of_nonouter η (-(K'r : ℤ)) (2 * K'r) hltq noq
  refine ⟨-(K'r : ℤ) + (jp : ℤ), -(K'r : ℤ) + (jq : ℤ), by rw [fp, hjp], by rw [fq, hjq], ?_⟩
  -- the chain of equivalences
  have hip : faceT ξ (-(K : ℤ)) (2 * K) dp.1 = some i := by rw [← hdpf, hp]
  have hiq : faceT ξ (-(K : ℤ)) (2 * K) dq.1 = some i' := by rw [← hdqf, hq]
  have hdqR : (winRF ξ K).edgeInv dq ∈ (winRF ξ K).Reach R :=
    hdqc dq (Equiv.Perm.SameCycle.refl _ _)
  have e1 := faceT_eq_iff hip hiq
  have e2 := faceIdOfDart_iff_sameCycle (good_stage ξ (-(K : ℤ)) (2 * K))
    (facesShape_stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)) hdpno hdqno
  have e3 := hι.phi_sameCycle_iff hdpc hdqR
  have e4 := faceIdOfDart_iff_sameCycle (good_stage η (-(K'r : ℤ)) (2 * K'r))
    (facesShape_stageN (shiftSeq η (-(K'r : ℤ))) (2 * K'r)) (d := ι ((winRF ξ K).edgeInv dp))
    (d' := ι ((winRF ξ K).edgeInv dq)) nop noq
  have e5 := faceT_eq_iff hjp hjq
  rw [winRF_phi] at e3
  rw [winRF_phi] at e3
  exact e1.trans (e2.trans (e3.trans (e4.symm.trans e5.symm)))

/-- **Swapped data.**  The same statement for the swapped pair `(η, ξ)` with the inverse time map: a face of
`η` on the side `τ` of the edge `s` gives a face of `ξ` on the side `!τ` of the edge `tm.symm s`, and
coincidences are reflected. -/
theorem faceSide_mirror_symm {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ ≃ ℤ}
    (htm' : ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (tm.symm j)) {s s' : ℤ} {τ τ' : Bool} {k k' : ℤ}
    (hp : faceSidePlane η s τ = some k) (hq : faceSidePlane η s' τ' = some k') :
    ∃ i i' : ℤ, faceSidePlane ξ (tm.symm s) (!τ) = some i ∧
      faceSidePlane ξ (tm.symm s') (!τ') = some i' ∧ (k = k' ↔ i = i') := by
  have h1' : ballOfPlane ξ 0 = some x.mirror.mirror := by rw [LocalMap.mirror_mirror]; exact h1
  exact faceSide_mirror hη hξ h2 h1' (tm := tm.symm) htm' hp hq

/-- The faces correspond under the time bijection: a side `σ` of the edge `t` of `ξ` has a face iff the side
`!σ` of the edge `tm t` of `η` has one. -/
theorem faceSide_mirror_exists_iff {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ)
    (hη : VertexExh η) (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror)
    {tm : ℤ ≃ ℤ} (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j))
    (htm' : ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (tm.symm j)) (t : ℤ) (σ : Bool) :
    (∃ i, faceSidePlane ξ t σ = some i) ↔ ∃ k, faceSidePlane η (tm t) (!σ) = some k := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, -, hk, -, -⟩ := faceSide_mirror hξ hη h1 h2 htm hi hi
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨i, -, hi, -, -⟩ := faceSide_mirror_symm hξ hη h1 h2 htm' hk hk
    simp only [Equiv.symm_apply_apply, Bool.not_not] at hi
    exact ⟨i, hi⟩

/-- Left faces of `ξ` correspond to right faces of `η` (the case `σ = false` of `faceSide_mirror`). -/
theorem faceLeftOf_mirror {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) {t t' : ℤ} {i i' : ℤ}
    (hp : faceLeftOf ξ t = some i) (hq : faceLeftOf ξ t' = some i') :
    ∃ k k' : ℤ, faceRightOf η (tm t) = some k ∧ faceRightOf η (tm t') = some k' ∧
      (i = i' ↔ k = k') := by
  unfold faceLeftOf faceRightOf at *
  have := faceSide_mirror hξ hη h1 h2 htm hp hq
  rw [Bool.not_false] at this
  exact this

/-- Right faces of `ξ` correspond to left faces of `η` (the case `σ = true` of `faceSide_mirror`). -/
theorem faceRightOf_mirror {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) {t t' : ℤ} {i i' : ℤ}
    (hp : faceRightOf ξ t = some i) (hq : faceRightOf ξ t' = some i') :
    ∃ k k' : ℤ, faceLeftOf η (tm t) = some k ∧ faceLeftOf η (tm t') = some k' ∧
      (i = i' ↔ k = k') := by
  unfold faceLeftOf faceRightOf at *
  have := faceSide_mirror hξ hη h1 h2 htm hp hq
  rw [Bool.not_true] at this
  exact this

/-- A left face and a right face of `ξ` coincide iff the image right and left faces of `η` coincide. -/
theorem faceLeftRight_mirror {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) {t t' : ℤ} {i i' : ℤ}
    (hp : faceLeftOf ξ t = some i) (hq : faceRightOf ξ t' = some i') :
    ∃ k k' : ℤ, faceRightOf η (tm t) = some k ∧ faceLeftOf η (tm t') = some k' ∧
      (i = i' ↔ k = k') := by
  unfold faceLeftOf faceRightOf at *
  have := faceSide_mirror hξ hη h1 h2 htm hp hq
  rw [Bool.not_false] at this; rw [Bool.not_true] at this
  exact this

end BipolarBusemann

end
