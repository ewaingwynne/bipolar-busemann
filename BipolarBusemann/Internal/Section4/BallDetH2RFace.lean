module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2RRoot
public import BipolarBusemann.Internal.Section4.BallDetH2RUL
public import BipolarBusemann.Internal.Section4.SliceRegionFinMain
public import BipolarBusemann.Internal.Section4.CompareFace

/-!
# `h2`: faces of `M̂'` and the stage embedding (packet H2-rest, gap 1 tools)

Setting of `CompareBase` at a west time `n` (`(stageN ζ₀ n).UL.length = 1`), `ζ₀ = shiftSeq ξ 0`,
`ζ' = shiftSeq ξ n`.

* `beta_left_face`: an edge of `β_n` has a left face, which is a left face of `β_n`.
* `side_iff_prime`: for the edge `λ'_i` of `M_{n,∞}`: it is in the closed left side of `β_n` iff `λ_{n+i}` is an
  edge of `PrimeEdges ξ n`.
* `face_cycle_west`, `face_rec_image`: the edges of a face of `M_{0,∞}` created at a step `n + t` before the end of
  the stage `K` are images by the stage embedding of edges of the stage `K` of `M_{n,∞}`.
* `prime_edge_image`: an edge of `PrimeEdges ξ n` of the stage `n + K` which is present if active (e.g. at a frozen
  vertex) is an image of an edge of `M_{n,∞}` of the stage `K`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}

/-- an edge of `β_n` has a left face, which is a left face of `β_n` -/
theorem beta_left_face (hc : CmpCtx ξ n) {i : ℕ}
    (hb : lamId (shiftSeq ξ (n : ℤ)) i ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ))) :
    ∃ J, faceSideHalf (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) i) false =
        some (lamId (shiftSeq ξ (n : ℤ)) J) ∧
      lamId (shiftSeq ξ (n : ℤ)) J ∈ LeftFacesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) := by
  obtain ⟨k0, hk0, hbV⟩ := betaEdgesHalf_lam hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩ hb
  have hki : k0 = i := KState.lamId_inj _ hk0.symm
  subst hki
  obtain ⟨jL, jR, hL', hR'⟩ := faces_of_exh hc.hO ((n : ℤ) + (k0 : ℤ))
  have hseed : jL ∈ LeftFacesPlane ξ (betaLSet ξ (n : ℤ) ∪ betaVSet ξ (n : ℤ)) :=
    leftFace_seed (Or.inr hbV) hL'
  obtain ⟨hnj, -⟩ := leftFaces_gt hc.hO hc.hV hc.hA hc.h213 hseed
  have hh := faceSidePlane_to_half ξ (n : ℤ) k0 false
    (show faceSidePlane ξ ((n : ℤ) + (k0 : ℤ)) false = some jL from hL') hnj
  exact ⟨_, hh, _, hb, _, hh, ReflTransGen.refl⟩

/-- **Present edges: the edges of the closed left side of `β_n` are the edges of `M̂'`.** -/
theorem side_iff_prime (hc : CmpCtx ξ n) (i : ℕ) :
    lamId (shiftSeq ξ (n : ℤ)) i ∈
        SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true ↔
      lamId (shiftSeq ξ 0) (n + i) ∈ PrimeEdges ξ n := by
  constructor
  · intro h
    rcases mem_sideEdgesHalf_true.1 h with hb | ⟨f, hf, hs⟩
    · obtain ⟨J, hJ, hJL⟩ := beta_left_face hc hb
      exact ⟨_, ⟨J, hJL, rfl⟩, false, faceSide_prime_to_half0 hJ⟩
    · have hs' : ∃ σ, faceSideHalf (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) i) σ = some f := by
        rcases hs with hs | hs
        · exact ⟨false, hs⟩
        · exact ⟨true, hs⟩
      obtain ⟨σ, hσ⟩ := hs'
      obtain ⟨t, x, y, hz, hF, -⟩ := faceSide_origin _ hσ
      subst hF
      exact ⟨_, ⟨t + 1, hf, rfl⟩, σ, faceSide_prime_to_half0 hσ⟩
  · rintro ⟨f, hP, σ, hσ⟩
    obtain ⟨J, hJ1, rfl, hJL⟩ := prime_face_id hP
    obtain ⟨J', hF, hs⟩ := faceSide_half0_to_prime_of_new hσ (prime_not_old hP)
    have := KState.lamId_inj _ hF
    have hJJ : J = J' := by omega
    subst hJJ
    rw [mem_sideEdgesHalf_true]
    exact Or.inr ⟨_, hJL, by cases σ <;> simp_all⟩




/-- the recorded face of a face step of `ζ'` and of `Z` are the same cycle, up to the embedding -/
theorem face_cycle_west {Z ζ' : ℕ → Step} {n : ℕ} (hζ : ∀ i, Z (n + i) = ζ' i)
    {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ' K) (stageN Z (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId ζ' t') = lamId Z (n + t'))
    {t x y : ℕ} (hz : ζ' t = Step.face x y) (ht : t + 1 ≤ K) :
    KState.faceCycle (mapFace π (newFace (stageN ζ' t) x y)) =
      KState.faceCycle (newFace (stageN Z (n + t)) x y) := by
  have hS := good_stageN Z (n + K)
  have hz' : Z (n + t) = Step.face x y := by rw [hζ]; exact hz
  have hrl : newFace (stageN ζ' t) x y ∈ (stageN ζ' K).faces :=
    (stage_faces_prefix ζ' (show t + 1 ≤ K by omega)).subset (newFace_mem hz)
  obtain ⟨F, hFS⟩ := hV.emb.faces
  have hrl' : mapFace π (newFace (stageN ζ' t) x y) ∈ (stageN Z (n + K)).faces := by
    rw [hFS]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hrl, rfl⟩)
  have hrl'' : newFace (stageN Z (n + t)) x y ∈ (stageN Z (n + K)).faces :=
    (stage_faces_prefix Z (show n + t + 1 ≤ n + K by omega)).subset (newFace_mem hz')
  have hl : lamId ζ' (t + 1) = (stageN ζ' t).E.length + KState.fm (stageN ζ' t) x := lamId_face hz
  have hl' : lamId Z (n + t + 1) = (stageN Z (n + t)).E.length + KState.fm (stageN Z (n + t)) x :=
    lamId_face hz'
  have hT1 : (mapFace π (newFace (stageN ζ' t) x y)).2 =
      lamId Z (n + t + 1) :: (List.map (fun i => (stageN ζ' t).E.length +
        KState.fm (stageN ζ' t) x + 1 + i) (List.range y)).map π := by
    have := hlam (t + 1) (by omega)
    rw [show n + t + 1 = n + (t + 1) by omega, ← this]
    simp [mapFace, newFace, hl]
  have hT2 : (newFace (stageN Z (n + t)) x y).2 = lamId Z (n + t + 1) ::
      (List.range y).map (fun i => (stageN Z (n + t)).E.length +
        KState.fm (stageN Z (n + t)) x + 1 + i) := by
    simp [newFace, hl']
  exact faceCycle_eq_of_mem hS hrl' hrl''
    (d := 2 * lamId Z (n + t + 1) + 1)
    (by rw [mem_faceCycle]; exact Or.inr ⟨_, by rw [hT1]; simp, rfl⟩)
    (by rw [mem_faceCycle]; exact Or.inr ⟨_, by rw [hT2]; simp, rfl⟩)

/-- every edge on the recorded face of a face step before the stage `K` is an image of an edge of the small stage -/
theorem face_rec_image {Z ζ' : ℕ → Step} {n : ℕ} (hζ : ∀ i, Z (n + i) = ζ' i)
    {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ' K) (stageN Z (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId ζ' t') = lamId Z (n + t'))
    {t x y : ℕ} (hz : ζ' t = Step.face x y) (ht : t + 1 ≤ K) {e' : ℕ}
    (he : e' ∈ (newFace (stageN Z (n + t)) x y).1 ∨ e' ∈ (newFace (stageN Z (n + t)) x y).2) :
    ∃ e, e < (stageN ζ' K).E.length ∧ π e = e' := by
  have hc := face_cycle_west hζ hV hlam hz ht
  have hlt : lamId ζ' (t + 1) < (stageN ζ' K).E.length := lamId_lt_ext ζ' ht
  have hl : lamId ζ' (t + 1) = (stageN ζ' t).E.length + KState.fm (stageN ζ' t) x := lamId_face hz
  have hlen := len_face hz
  have hmono := stageN_E_mono ζ' ht
  rcases he with he | he
  · have hd : 2 * e' ∈ KState.faceCycle (newFace (stageN Z (n + t)) x y) := by
      rw [mem_faceCycle]; exact Or.inl ⟨e', he, rfl⟩
    rw [← hc, mem_faceCycle] at hd
    rcases hd with ⟨a, ha, h⟩ | ⟨b, hb, h⟩
    · obtain ⟨e, he1, rfl⟩ := List.mem_map.1 ha
      have : π e = e' := by omega
      refine ⟨e, ?_, this⟩
      have := newFace_left_lt hz he1
      omega
    · omega
  · have hd : 2 * e' + 1 ∈ KState.faceCycle (newFace (stageN Z (n + t)) x y) := by
      rw [mem_faceCycle]; exact Or.inr ⟨e', he, rfl⟩
    rw [← hc, mem_faceCycle] at hd
    rcases hd with ⟨a, ha, h⟩ | ⟨b, hb, h⟩
    · omega
    · obtain ⟨e, he1, rfl⟩ := List.mem_map.1 hb
      have : π e = e' := by omega
      refine ⟨e, ?_, this⟩
      simp only [newFace, List.mem_cons, List.mem_map, List.mem_range] at he1
      rcases he1 with h1 | ⟨a, ha, h1⟩ <;> omega


theorem shiftSeq_west {ξ : ℤ → Step} (n : ℕ) : ∀ i, shiftSeq ξ 0 (n + i) = shiftSeq ξ (n : ℤ) i := fun i => by
  rw [shiftSeq_natCast]; rfl

/-- **An edge of `M̂'` at a frozen vertex is the image of an edge of the small stage.** -/
theorem prime_edge_image {ξ : ℤ → Step} {n : ℕ}
    (hW : (stageN (shiftSeq ξ 0) n).UL.length = 1) {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN (shiftSeq ξ (n : ℤ)) K) (stageN (shiftSeq ξ 0) (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId (shiftSeq ξ (n : ℤ)) t') = lamId (shiftSeq ξ 0) (n + t'))
    {e' : ℕ} (heP : e' ∈ PrimeEdges ξ n) (hlt : e' < (stageN (shiftSeq ξ 0) (n + K)).E.length)
    (hfp : IsActiveEdge (shiftSeq ξ 0) e' → ((stageN (shiftSeq ξ 0) (n + K)).edge e').missing = false) :
    ∃ e, e < (stageN (shiftSeq ξ (n : ℤ)) K).E.length ∧ π e = e' := by
  have hζ := shiftSeq_west (ξ := ξ) n
  obtain ⟨f, hP, σ, hσ⟩ := heP
  obtain ⟨J, hJ1, rfl, -⟩ := prime_face_id hP
  obtain ⟨t', x, y, hz, hF, hmem⟩ := faceSide_origin _ hσ
  have ht' : t' + 1 = n + J := KState.lamId_inj _ hF.symm
  obtain ⟨t, rfl⟩ : ∃ t, t' = n + t := ⟨t' - n, by omega⟩
  have hz' : shiftSeq ξ (n : ℤ) t = Step.face x y := by rw [← hζ]; exact hz
  by_cases htK : t + 1 ≤ K
  · refine face_rec_image hζ hV hlam hz' htK ?_
    cases σ
    · exact Or.inl (by simpa using hmem)
    · exact Or.inr (by simpa using hmem)
  · -- the face is created after the stage `K`: the edge is an upper-left edge
    have hKt : n + K ≤ n + t := by omega
    have hmono := stageN_E_mono (shiftSeq ξ 0) hKt
    have hUL : e' ∈ (stageN (shiftSeq ξ 0) (n + t)).UL := by
      cases σ
      · have h1 : e' ∈ (newFace (stageN (shiftSeq ξ 0) (n + t)) x y).1 := by simpa using hmem
        rcases newFace_left h1 with h | h
        · exact List.mem_of_mem_drop h
        · omega
      · exfalso
        have h1 : e' ∈ (newFace (stageN (shiftSeq ξ 0) (n + t)) x y).2 := by simpa using hmem
        simp only [newFace, List.mem_cons, List.mem_map, List.mem_range] at h1
        rcases h1 with h | ⟨a, ha, h⟩ <;> omega
    obtain ⟨πt, ψt, hVt, hlamt, -⟩ := embV_run_coh hζ t
    rw [emb_UL_west hζ hW hVt] at hUL
    obtain ⟨e'', he'', hee⟩ := List.mem_map.1 hUL
    have hpres'' : ((stageN (shiftSeq ξ (n : ℤ)) t).edge e'').missing = false :=
      (good_stageN _ t).inv.wf.ul _ he''
    have hlt'' : e'' < (stageN (shiftSeq ξ (n : ℤ)) t).E.length := (good_stageN _ t).inv.wf.ul_lt _ he''
    obtain ⟨j, hjt, rfl⟩ := present_is_lam _ t e'' hlt'' hpres''
    rw [hlamt j hjt] at hee
    have hact : IsActiveEdge (shiftSeq ξ 0) e' := ⟨n + j, hee⟩
    obtain ⟨i', hi', hi'e⟩ := present_is_lam _ (n + K) e' hlt (hfp hact)
    rw [← hee] at hi'e
    have := KState.lamId_inj _ hi'e
    have hjK : j ≤ K := by omega
    exact ⟨lamId (shiftSeq ξ (n : ℤ)) j, lamId_lt_ext _ hjK, by rw [hlam j hjK, hee]⟩



end BipolarBusemann.Internal.Section4

end
