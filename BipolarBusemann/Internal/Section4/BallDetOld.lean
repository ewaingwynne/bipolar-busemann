module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetSetLeftOld
public import BipolarBusemann.Internal.Section4.RigidHdetSetLeftAe
public import BipolarBusemann.Internal.Section4.HatPrimePlane
public import BipolarBusemann.Internal.Section4.HatPrimeStubS1
public import BipolarBusemann.Internal.Section4.Lemma43EastMain

/-!
# `BallDet`, step 1: clause 1 of the set identifications, almost surely (packet BALLDET-F)

Setting of `CompareBase`: `ζ' = shiftSeq ξ n`, `ẑ = Zhat ζ'`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`, `n = τ_k = η_k`, `k ≥ 0`
(an east time: the active edge `λ_n` is on the lower-right boundary and has no face on its right).

* `faceSide_true_eta`: at an east time `η_k` the active edge has no face on its right.
* `oldFace_mem_leftFaces` (`hOldL` of `sideEdges_left_old_prime_hat_of`): at an east time every old face is a left
  face of `ι ∘ q`.  Induction along the left faces of the edges `λ_{t+1}`: the left face of `λ_{t+1}` is an older
  face, or it is created after time `n`; then `λ_{t+1}` straddles `n`, is an edge of `β_n^L`, and its left face is a
  face of `M̂'_{n,∞}`.
* `oldNew_prime_or_hat` (`hOldNew`): a new left face of `ι ∘ q` across an edge off `ι ∘ q` from an old face is a face
  of `M̂'_{n,∞}`; the other possibility (the image of a face of `M(ẑ)`, necessarily a right face of `q`) is excluded
  by the Jordan fact J1.
* `ae_sideEdges_left_old_prime_hat`: **clause 1 almost surely**: for `k ≥ 0` and `n = τ_k` the closed left side of
  `ι ∘ P̂` in `M_{0,∞}` is `OldEdges ∪ PrimeEdges ∪ ι '' (closed left side of P̂ in M(Ẑ))`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Relation MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Internal.LocalLimit.Ball

/-- At an east time `η_k` the active edge has no face on its right. -/
theorem faceSide_true_eta {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    faceSideHalf ζ (lamId ζ (eta ζ k)) true = none := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [eta_zero]; exact faceSide_true_zero ζ
  · obtain ⟨n0, hn0, -, hLR, -⟩ := eta_new hR hk
    rw [hn0]
    rcases LR_step_cases ζ n0 with h | ⟨-, hz, hUR, -⟩
    · exfalso
      rw [h] at hLR
      have := congrArg List.length hLR
      simp at this
    · have hstep : (stageN ζ n0).step Step.east = (stageN ζ n0).stepEast := rfl
      have hlam : lamId ζ (n0 + 1) = (stageN ζ n0).E.length := by
        rw [lamId_succ, hz, hstep]; exact active_stepEast_nil hUR
      have hE : (stageN ζ (n0 + 1)).E.length = (stageN ζ n0).E.length + 1 := by
        rw [stageN_succ413, hz, hstep, (stepEast_nil_fields _ hUR).1]
        simp
      cases h : faceSideHalf ζ (lamId ζ (n0 + 1)) true with
      | none => rfl
      | some f =>
        exfalso
        obtain ⟨t, x, y, hz', -, hmem⟩ := faceSide_origin ζ h
        simp only [ite_true] at hmem
        have h1 := (newFace_cr hz' hmem).2
        have h2 := face_edges_lt hz' (Or.inr hmem)
        rcases Nat.lt_trichotomy t n0 with ht | ht | ht
        · have := stageN_E_mono ζ (show t + 1 ≤ n0 by omega)
          omega
        · subst ht; rw [hz] at hz'; cases hz'
        · have := stageN_E_mono ζ (show n0 + 1 ≤ t by omega)
          omega

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc in
/-- An edge `λ_m`, `m < n`, whose plane faces straddle `n` has a face of `M̂'_{n,∞}` on its left. -/
theorem prime_of_straddle {m : ℕ} (hm : m < n) {jL jR : ℤ} (hL : faceLeftOf ξ (m : ℤ) = some jL)
    (hR : faceRightOf ξ (m : ℤ) = some jR) (hjL : (n : ℤ) < jL) :
    PrimeFace ξ n (lamId (shiftSeq ξ 0) (jL - 0).toNat) := by
  have hTD := time_dictionary hL hR
  have hstr := (straddle_iff hc.hO (n : ℤ) (m : ℤ) jL jR hL hR).mp ⟨by omega, hjL⟩
  have hβ : (m : ℤ) ∈ betaLSet ξ (n : ℤ) := by
    rcases hstr with h | h | ⟨k, hk⟩
    · omega
    · exact h
    · have := hc.h213.2.2.2.2.2 k _ hk
      omega
  have hseed : jL ∈ LeftFacesPlane ξ (betaLSet ξ (n : ℤ) ∪ betaVSet ξ (n : ℤ)) :=
    leftFace_seed (Or.inl hβ) hL
  have hP := leftFacesHalf_of_plane ξ hc.hO hc.hV hc.hA hc.h213 (hB_of_cmp hc) hseed
  refine ⟨(jL - (n : ℤ)).toNat, hP, ?_⟩
  congr 1
  omega

include hc hg hq in
/-- **`hOldL`: at an east time every old face is a left face of `ι ∘ q`.** -/
theorem oldFace_mem_leftFaces
    (hE : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) n) true = none) {f : ℕ}
    (hf : OldFace (shiftSeq ξ 0) n f) :
    f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
  obtain ⟨t, ht, x, y, hz, rfl⟩ := hf
  suffices H : ∀ m, ∀ t, n - t = m → t < n → ∀ x y, (shiftSeq ξ 0) t = Step.face x y →
      lamId (shiftSeq ξ 0) (t + 1) ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) from
    H _ t rfl ht x y hz
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm ht x y hz
    have hr : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (t + 1)) true =
        some (lamId (shiftSeq ξ 0) (t + 1)) :=
      faceSide_newFace _ hz (right := true) (by simpa using (lam_mem_UL hz).2)
    have htn : t + 1 ≠ n := by
      intro h
      rw [h, hE] at hr
      cases hr
    obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hc.hO (((t + 1 : ℕ)) : ℤ)
    have hTD := time_dictionary hL hR
    have hl : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (t + 1)) false =
        some (lamId (shiftSeq ξ 0) (jL - 0).toNat) :=
      (side_dict ξ 0 (t + 1) false).2 ⟨jL, by omega, by rw [zero_add]; exact hL, rfl⟩
    have hnP : lamId (shiftSeq ξ 0) (t + 1) ∉ hatEdgeId ξ n '' Set.range q := by
      rintro ⟨p, hp, hpe⟩
      obtain ⟨i, rfl⟩ := hat_range_active hq p hp
      rw [hatEdgeId_lam] at hpe
      have := KState.lamId_inj _ hpe
      omega
    by_cases hjn : jL ≤ (n : ℤ)
    · obtain ⟨t', x', y', hz', hF', -⟩ := faceSide_origin _ hl
      have h1 : (jL - 0).toNat = t' + 1 := KState.lamId_inj _ hF'
      have hold := ih (n - t') (by omega) t' rfl (by omega) x' y' hz'
      rw [← hF'] at hold
      exact leftFaces_cross hnP false hl (by simpa using hr) hold
    · have hprime := prime_of_straddle hc (m := t + 1) (by omega) hL hR (by omega)
      exact leftFaces_cross hnP false hl (by simpa using hr) (prime_mem_leftFaces hc hg hq hprime)

include hc hg hq in
/-- **`hOldNew`: a new left face of `ι ∘ q` next to an old face is a face of `M̂'_{n,∞}`.** -/
theorem oldNew_prime_or_hat
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (e : ℕ) (s : Bool) (b g : ℕ) (hn : e ∉ hatEdgeId ξ n '' Set.range q)
    (hb : faceSideHalf (shiftSeq ξ 0) e s = some b) (hg' : faceSideHalf (shiftSeq ξ 0) e (!s) = some g)
    (hold : OldFace (shiftSeq ξ 0) n b)
    (hgL : g ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q))
    (hgn : ¬ OldFace (shiftSeq ξ 0) n g) :
    PrimeFace ξ n g ∨ ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), g = hatEdgeId ξ n fh := by
  left
  have hlt : e < (stageN (shiftSeq ξ 0) n).E.length := old_face_edge_lt hold hb
  have hact : ∃ m, e = lamId (shiftSeq ξ 0) m := by
    cases s
    · exact active_of_faceSides _ hb (by simpa using hg')
    · exact active_of_faceSides _ (by simpa using hg') hb
  obtain ⟨m, rfl⟩ := hact
  obtain ⟨Jb, hJb0, hJbP, hbJ⟩ := (side_dict ξ 0 m s).1 hb
  obtain ⟨Jg, hJg0, hJgP, hgJ⟩ := (side_dict ξ 0 m (!s)).1 hg'
  rw [zero_add] at hJbP hJgP
  obtain ⟨t0, ht0, x0, y0, hz0, hbb⟩ := hold
  have hJb : (Jb - 0).toNat = t0 + 1 := KState.lamId_inj _ (hbJ.symm.trans hbb)
  obtain ⟨t1, x1, y1, hz1, hg1, hmem1⟩ := faceSide_origin _ hg'
  have hJg : (Jg - 0).toNat = t1 + 1 := KState.lamId_inj _ (hgJ.symm.trans hg1)
  have hnt1 : n ≤ t1 := by
    by_contra hcon
    exact hgn ⟨t1, by omega, x1, y1, hz1, hg1⟩
  cases s with
  | false =>
    exfalso
    have hL : faceLeftOf ξ (m : ℤ) = some Jb := hJbP
    have hR : faceRightOf ξ (m : ℤ) = some Jg := hJgP
    have := time_dictionary hL hR
    omega
  | true =>
    have hL : faceLeftOf ξ (m : ℤ) = some Jg := hJgP
    have hR : faceRightOf ξ (m : ℤ) = some Jb := hJbP
    simp only [Bool.not_true] at hg' hmem1
    simp only [Bool.false_eq_true, ite_false] at hmem1
    rcases Nat.lt_or_ge m n with hmn | hmn
    · have hprime := prime_of_straddle hc hmn hL hR (by omega)
      rw [← hgJ] at hprime
      exact hprime
    · -- `λ_m` is the image of an edge of `M(ẑ)` with no right face
      exfalso
      have hi : ∃ i, hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) = lamId (shiftSeq ξ 0) m := by
        rcases Nat.eq_or_lt_of_le hmn with h | h
        · exact ⟨0, by rw [hatEdgeId_zero, h]⟩
        · have hUL : lamId (shiftSeq ξ 0) m ∈ (stageN (shiftSeq ξ 0) t1).UL := by
            have hmono := stageN_E_mono (shiftSeq ξ 0) hnt1
            simp only [newFace, List.mem_append, List.mem_map, List.mem_range] at hmem1
            rcases hmem1 with ⟨a, -, ha⟩ | h'
            · omega
            · exact List.mem_of_mem_drop h'
          rcases (old_ul_or_ur (shiftSeq ξ 0) n hlt t1 hnt1).1 hUL with h' | h'
          · exfalso
            have hpres := (good_stageN (shiftSeq ξ 0) n).inv.wf.ul _ h'
            obtain ⟨i', hi', hl⟩ := present_is_lam (shiftSeq ξ 0) n _ hlt hpres
            have := KState.lamId_inj _ hl
            omega
          · exact stub_hat hc h' hUL hnt1
      obtain ⟨i, hi⟩ := hi
      have hên : lamId (Zhat (shiftSeq ξ (n : ℤ))) i ∉ Set.range q := fun hh => hn ⟨_, hh, hi⟩
      have hrn : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) true =
          none := by
        cases hh : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) true with
        | none => rfl
        | some ĥ =>
          exfalso
          have h2 := faceSide_hat_to_half0 hc hh
          rw [hi] at h2
          have h3 : b = hatEdgeId ξ n ĥ := Option.some.inj (hb.symm.trans h2)
          exact hat_face_not_old hh (h3 ▸ ⟨t0, ht0, x0, y0, hz0, hbb⟩)
      obtain ⟨ĝ, hĝ, hĝR⟩ := quad_ext_right_leftFace hg X hq ⟨i, rfl⟩ hên hrn
      have h1 := faceSide_hat_to_half0 hc hĝ
      rw [hi] at h1
      have hgg : g = hatEdgeId ξ n ĝ := Option.some.inj (hg'.symm.trans h1)
      exact hJ g (hgg ▸ rightFaces_image hc hg hq hĝR) hgL

/-- **Clause 1 almost surely.**  For every `k ≥ 0` and `n = τ_k`, the closed left side of the q-most geodesic
`ι ∘ P̂` of `M_{0,∞}` consists of the edges bordering an old face, the edges bordering a face of `M̂'_{n,∞}`, and the
image under `ι = hatEdgeId ξ n` of the closed left side of `P̂` in `M(Ẑ)`. -/
theorem ae_sideEdges_left_old_prime_hat (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), 0 ≤ k → tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
          OldEdges ξ n ∪ PrimeEdges ξ n ∪
            hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true := by
  filter_upwards [cmpCtx_ae W, ae_beadGood_hat_tau W, ae_oscZ W, ae_qGeod_hat W X left,
    ae_qmost_hat_tau W X left, ae_rightFaces_inter_leftFaces_empty W X left] with ξ hcmp hbg hO hgeo huniq hJ1
    k n hk hkn q hq
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
  have hc := hcmp _ n hkn
  have hg := hbg _ n hkn
  have hR := hR_of_oscZ hO
  have hT : tauK (shiftSeq ξ 0) (j : ℤ) = some (eta (shiftSeq ξ 0) j) := tauK_pos hR j
  have hn : n = eta (shiftSeq ξ 0) j := Option.some.inj (hkn.symm.trans hT)
  subst hn
  obtain ⟨q', hq'0, hq'Q, hqk⟩ := hgeo _ _ hkn
  have hex0 : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (eta (shiftSeq ξ 0) j : ℤ))) 0 q := by
    have h := huniq _ _ hkn (endId (Zhat (shiftSeq ξ (eta (shiftSeq ξ 0) j : ℤ))) 0 false)
    rwa [endId_zero_false] at h
  have hqq : q = q' := hex0.unique hq hq'Q
  subst hqq
  have hJ := hJ1 _ _ hqk
  have hr : Set.range (fun i => hatEdgeId ξ (eta (shiftSeq ξ 0) j) (q i)) =
      hatEdgeId ξ (eta (shiftSeq ξ 0) j) '' Set.range q := by
    ext x; simp [Set.mem_range, Set.mem_image, eq_comm]
  rw [hr] at hJ
  have hJ' : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ (eta (shiftSeq ξ 0) j) '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ (eta (shiftSeq ξ 0) j) '' Set.range q) → False := by
    intro f hfR hfL
    have : f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ (eta (shiftSeq ξ 0) j) '' Set.range q) ∩
        LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ (eta (shiftSeq ξ 0) j) '' Set.range q) := ⟨hfR, hfL⟩
    rw [hJ] at this
    exact this
  exact sideEdges_left_old_prime_hat_of hc hg hq.1
    (fun e s b g => oldNew_prime_or_hat hc hg hq.1 hJ' e s b g)
    (fun f hf => oldFace_mem_leftFaces hc hg hq.1 (faceSide_true_eta hR j) hf)

end BipolarBusemann.Internal.Section4

end
