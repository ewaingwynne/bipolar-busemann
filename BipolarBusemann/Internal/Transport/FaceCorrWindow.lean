module

public import Mathlib
public import BipolarBusemann.Internal.Transport.FaceCorrPhi
public import BipolarBusemann.Internal.Boundary.FaceExTransport
public import BipolarBusemann.Internal.Boundary.FaceEx
public import BipolarBusemann.Internal.Boundary.Straddle

/-!
# Faces in the windows of a plane sequence (packet LL-T4e1, part 2)

For a plane sequence `ξ` and a label `(t, σ)` with `faceSidePlane ξ t σ = some i`, the dart of `λ_t` is off the
outer cycle of the window `m_{-K,K}` for all large `K`, and its `φ`-cycle, reversed, lies in `Reach r` of the
window map as soon as `r` and `K` are large.

* `loc_face_cycle`: a local embedding maps the `φ`-cycle of a dart off the outer cycle onto a `φ`-cycle;
* `exists_face_stage`: the dart is off the outer cycle in all large windows;
* `exists_loc_window`: windows `K₁ ≤ K` are related by a local embedding compatible with labels and reaches;
* `exists_face_cyc`: the face windows.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState Filter

/-- A local embedding maps the `φ`-cycle of a dart off the outer cycle onto the `φ`-cycle of the image. -/
theorem loc_face_cycle {s S : KState} (hs : Good s) (hS : Good S) {π ψ : ℕ → ℕ} (h : Loc s S π ψ)
    {d : Fin (2 * s.E.length)} (hno : d.1 ∉ s.outerCycle) :
    (locDart h d).1 ∉ S.outerCycle ∧
      ∀ y : Fin (2 * S.E.length), (phiOf hS).SameCycle (locDart h d) y →
        ∃ x, (phiOf hs).SameCycle d x ∧ y = locDart h x := by
  obtain ⟨rl, hrl, hdl⟩ := Emb.face_dart hs d.2 hno
  obtain ⟨F, G, hF⟩ := h.faces
  have hrl' : mapFace π rl ∈ S.faces := by
    rw [hF]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨rl, hrl, rfl⟩))
  have hdl' : pD π d.1 ∈ faceCycle (mapFace π rl) := by
    rw [faceCycle_map]; exact List.mem_map_of_mem hdl
  refine ⟨faceCycle_not_outer hS hrl' hdl', fun y hy => ?_⟩
  have hy' : y.1 ∈ faceCycle (mapFace π rl) :=
    CycPart.mem_of_sameCycle hS.perm (faceCycle_mem_cycles hrl') (x := locDart h d) hdl' hy
  rw [faceCycle_map] at hy'
  obtain ⟨x', hx', hxy⟩ := List.mem_map.mp hy'
  have hlt := faceCycle_lt hs hrl hx'
  exact ⟨⟨x', hlt⟩, CycPart.sameCycle_of_mem hs.perm (faceCycle_mem_cycles hrl) hdl hx',
    Fin.ext hxy.symm⟩

theorem winRF_phi (ξ : ℤ → Step) (K : ℕ) :
    (winRF ξ K).phi = phiOf (good_stage ξ (-(K : ℤ)) (2 * K)) := kRF_phi _ _

theorem dartLab_sideDart (ξ : ℤ → Step) {K : ℕ} {t : ℤ} (h1 : -(K : ℤ) ≤ t) (h2 : t ≤ K) (σ : Bool) :
    dartLab ξ (-(K : ℤ)) (2 * K) (sideDart ξ (-(K : ℤ)) t σ) = some (t, σ) := by
  rw [dartLab_eq_some]
  refine ⟨(t - -(K : ℤ)).toNat, by omega, ?_, by omega, ?_⟩
  · cases σ <;> simp [sideDart] <;> omega
  · cases σ <;> simp [sideDart]

theorem sideDart_lt (ξ : ℤ → Step) {K : ℕ} {t : ℤ} (h1 : -(K : ℤ) ≤ t) (h2 : t ≤ K) (σ : Bool) :
    sideDart ξ (-(K : ℤ)) t σ < 2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length :=
  (dartLab_present _ _ _ _ (dartLab_sideDart ξ h1 h2 σ)).1

/-- The plane face of `(t, σ)` is the stage face of its dart when the dart is off the outer cycle. -/
theorem faceSidePlane_eq_faceT (ξ : ℤ → Step) {K : ℕ} {t : ℤ} (h1 : -(K : ℤ) ≤ t) (h2 : t ≤ K)
    (σ : Bool) (hno : sideDart ξ (-(K : ℤ)) t σ ∉ (stage ξ (-(K : ℤ)) (2 * K)).outerCycle) :
    faceSidePlane ξ t σ = faceT ξ (-(K : ℤ)) (2 * K) (sideDart ξ (-(K : ℤ)) t σ) := by
  have e : -(K : ℤ) + (((t - -(K : ℤ)).toNat : ℕ) : ℤ) = t := by omega
  have := faceSide_of_stage ξ (-(K : ℤ)) (2 * K) (t - -(K : ℤ)).toNat σ
    (lamId_lt_ext _ (by omega)) hno
  rwa [e] at this

/-- **The dart of a plane face is off the outer cycle in all large windows.** -/
theorem exists_face_stage (ξ : ℤ → Step) {t : ℤ} {σ : Bool} {i : ℤ}
    (hp : faceSidePlane ξ t σ = some i) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K → -(K : ℤ) ≤ t ∧ t ≤ K ∧
      sideDart ξ (-(K : ℤ)) t σ ∉ (stage ξ (-(K : ℤ)) (2 * K)).outerCycle := by
  obtain ⟨a, hat, hk⟩ := ((faceSide_eventually hp).exists)
  obtain ⟨k, hk1, hk2⟩ := (hk.and (eventually_ge_atTop (t - a).toNat)).exists
  have hfs : ∃ f, faceIdOfDart (stage ξ a k) (sideDart ξ a t σ) = some f := by
    unfold faceT at hk1
    obtain ⟨f, hf, -⟩ := Option.bind_eq_some_iff.1 hk1
    exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := hfs
  obtain ⟨rl, hrl, hdl, -⟩ := faceIdOfDart_spec hf
  have hgood := good_stage ξ a k
  have hlt := faceCycle_lt hgood hrl hdl
  have hno := faceCycle_not_outer hgood hrl hdl
  refine ⟨max (-a).toNat (a + k).toNat, fun K hK => ?_⟩
  have hK1 : (-a).toNat ≤ K := le_trans (le_max_left _ _) hK
  have hK2 : (a + k).toNat ≤ K := le_trans (le_max_right _ _) hK
  have hb1 : -(K : ℤ) ≤ t := by omega
  have hb2 : t ≤ K := by omega
  refine ⟨hb1, hb2, ?_⟩
  obtain ⟨π, ψ, hL, -, hlam⟩ := exists_loc_embed ξ (a := a) (a' := -(K : ℤ)) (k := k) (k' := 2 * K)
    (by omega) (by omega)
  obtain ⟨f', -, hf2⟩ := Loc.faceId_transport (good_stage ξ a k) (good_stage ξ (-(K : ℤ)) (2 * K))
    (facesShape_stageN _ _) (facesShape_stageN _ _) hL hlt hno
  have hpd : pD π (sideDart ξ a t σ) = sideDart ξ (-(K : ℤ)) t σ := by
    have hidx : (a - -(K : ℤ)).toNat + (t - a).toNat = (t - -(K : ℤ)).toNat := by omega
    have h3 := hlam (t - a).toNat (by omega)
    rw [hidx] at h3
    cases σ
    · simp only [sideDart, Bool.false_eq_true, ite_false, add_zero]
      rw [pD_fwd, h3]
    · simp only [sideDart, ite_true]
      rw [pD_bwd, h3]
  rw [hpd] at hf2
  obtain ⟨rl2, hrl2, hdl2, -⟩ := faceIdOfDart_spec hf2
  exact faceCycle_not_outer (good_stage ξ (-(K : ℤ)) (2 * K)) hrl2 hdl2

/-- Windows `K₁ ≤ K`: a local embedding compatible with labels and reaches. -/
theorem exists_loc_window (ξ : ℤ → Step) {K1 K : ℕ} (hK : K1 ≤ K) :
    ∃ (π ψ : ℕ → ℕ) (hL : Loc (stage ξ (-(K1 : ℤ)) (2 * K1)) (stage ξ (-(K : ℤ)) (2 * K)) π ψ),
      (∀ (d : Fin (2 * (stage ξ (-(K1 : ℤ)) (2 * K1)).E.length)) (l : ℤ × Bool),
        dartLab ξ (-(K1 : ℤ)) (2 * K1) d.1 = some l →
          dartLab ξ (-(K : ℤ)) (2 * K) (locDart hL d).1 = some l) ∧
      (∀ (r : ℕ) (d : Fin (2 * (stage ξ (-(K1 : ℤ)) (2 * K1)).E.length)),
        d ∈ (winRF ξ K1).Reach r → locDart hL d ∈ (winRF ξ K).Reach r) := by
  obtain ⟨π, ψ, hL, hinj, hlam⟩ := exists_loc_embed ξ (a := -(K1 : ℤ)) (a' := -(K : ℤ))
    (k := 2 * K1) (k' := 2 * K) (by omega) (by omega)
  have hroot : (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)).1 =
      pD π (rootFin (shiftSeq ξ (-(K1 : ℤ))) (2 * K1) K1 (by omega)).1 := by
    change 2 * lamId (shiftSeq ξ (-(K : ℤ))) K = pD π (2 * lamId (shiftSeq ξ (-(K1 : ℤ))) K1)
    rw [pD_fwd, hlam K1 (by omega)]
    have e : ((-(K1 : ℤ)) - -(K : ℤ)).toNat + K1 = K := by omega
    rw [e]
  refine ⟨π, ψ, hL, ?_, ?_⟩
  · intro d l hl
    unfold dartLab at hl ⊢
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hl
    obtain ⟨i, hi, rfl⟩ := exists_of_planeEdgeTime ht
    obtain ⟨hik, hlamid⟩ := edgeTime_some _ hi
    have h1 : (locDart hL d).1 / 2 =
        lamId (shiftSeq ξ (-(K : ℤ))) (((-(K1 : ℤ)) - -(K : ℤ)).toNat + i) := by
      change pD π d.1 / 2 = _
      rw [pD_div, ← hlam i hik, hlamid]
    have h2 : edgeTime (shiftSeq ξ (-(K : ℤ))) (2 * K) ((locDart hL d).1 / 2) =
        some (((-(K1 : ℤ)) - -(K : ℤ)).toNat + i) := by
      rw [h1]; exact edgeTime_lamId _ (by omega)
    rw [planeEdgeTime_of_some h2]
    simp only [Option.map_some]
    have h3 : (locDart hL d).1 % 2 = d.1 % 2 := pD_mod π d.1
    rw [h3]
    congr 2
    omega
  · intro r d hd
    exact locDart_mem_reach (good_stage ξ _ _) (good_stage ξ _ _) hL _ _ hroot r hd

/-- **Face windows.**  If the plane face of `(t, σ)` exists, then for all large windows `K` and radii `r`
the window map has a dart labelled `(t, σ)`, off the outer cycle, whose `φ`-cycle is, reversed, inside
`Reach r`, and whose stage face is the plane face. -/
theorem exists_face_cyc (ξ : ℤ → Step) {t : ℤ} {σ : Bool} {i : ℤ}
    (hp : faceSidePlane ξ t σ = some i) :
    ∃ r0 K0 : ℕ, ∀ K : ℕ, K0 ≤ K → ∀ r : ℕ, r0 ≤ r →
      ∃ d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length),
        dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (t, σ) ∧
        d.1 ∉ (stage ξ (-(K : ℤ)) (2 * K)).outerCycle ∧
        PartIso.CycIn (winRF ξ K) r d ∧
        faceSidePlane ξ t σ = faceT ξ (-(K : ℤ)) (2 * K) d.1 := by
  obtain ⟨K0, hK0⟩ := exists_face_stage ξ hp
  obtain ⟨hb1, hb2, hno0⟩ := hK0 K0 le_rfl
  obtain ⟨r0, hr0⟩ := exists_reach_all (good_stage ξ (-(K0 : ℤ)) (2 * K0))
    (rootFin (shiftSeq ξ (-(K0 : ℤ))) (2 * K0) K0 (by omega))
  refine ⟨r0, K0, fun K hK r hr => ?_⟩
  obtain ⟨hc1, hc2, hno⟩ := hK0 K hK
  obtain ⟨π, ψ, hL, hlab, hreach⟩ := exists_loc_window ξ hK
  let d1 : Fin (2 * (stage ξ (-(K0 : ℤ)) (2 * K0)).E.length) :=
    ⟨sideDart ξ (-(K0 : ℤ)) t σ, sideDart_lt ξ hb1 hb2 σ⟩
  have hd1lab : dartLab ξ (-(K0 : ℤ)) (2 * K0) d1.1 = some (t, σ) := dartLab_sideDart ξ hb1 hb2 σ
  have hlab' := hlab d1 _ hd1lab
  have hdeq : (locDart hL d1).1 = sideDart ξ (-(K : ℤ)) t σ :=
    dartLab_inj ξ (-(K : ℤ)) (2 * K) hlab' (dartLab_sideDart ξ hc1 hc2 σ)
  refine ⟨locDart hL d1, hlab', (loc_face_cycle (good_stage ξ _ _) (good_stage ξ _ _) hL hno0).1,
    ?_, ?_⟩
  · intro x hx
    rw [winRF_phi] at hx
    obtain ⟨x1, -, rfl⟩ := (loc_face_cycle (good_stage ξ _ _) (good_stage ξ _ _) hL hno0).2 x hx
    have hrr : locDart hL ((winRF ξ K0).edgeInv x1) ∈ (winRF ξ K).Reach r :=
      Reach_mono _ hr (hreach r0 _ (hr0 _))
    have : (winRF ξ K).edgeInv (locDart hL x1) = locDart hL ((winRF ξ K0).edgeInv x1) :=
      Fin.ext (by
        change (locDart hL x1).1 ^^^ 1 = pD π (x1.1 ^^^ 1)
        rw [pD_xor1]; rfl)
    rw [this]; exact hrr
  · rw [hdeq]
    exact faceSidePlane_eq_faceT ξ hc1 hc2 σ hno

end BipolarBusemann

end
