module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.TD
public import BipolarBusemann.Internal.Infinite.PlaneConst
public import BipolarBusemann.Internal.LocalLimit.BallWindow
public import BipolarBusemann.Internal.LocalLimit.BallExhaust
public import BipolarBusemann.Internal.Quadrant.BeadFaceShape

/-!
# Lemma 2.13, submap: face ids are transported by local embeddings (packet IN5, FS-ex part 1)

For a local embedding `Loc s S π ψ`, a dart of `s` off the outer cycle lies on a recorded face of `s`,
and the image dart lies on the image face: `faceIdOfDart S (pD π d) = (faceIdOfDart s d).map π`.
Consequently, if the dart of `λ_t` is off the outer cycle in a stage `(a, N)`, the double limit
`faceSidePlane` equals the face seen in that stage (`faceSide_of_stage`).
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Ball

theorem Loc.faceId_transport {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (hsh : FacesShape s) (hSh : FacesShape S) (h : Loc s S π ψ) {d : ℕ} (hd : d < 2 * s.E.length)
    (hno : d ∉ s.outerCycle) :
    ∃ f, faceIdOfDart s d = some f ∧ faceIdOfDart S (pD π d) = some (π f) := by
  obtain ⟨rl, hrl, hdl⟩ := Emb.face_dart hs hd hno
  obtain ⟨lam, T, hl, -⟩ := hsh rl hrl
  obtain ⟨F, G, hF⟩ := h.faces
  have hrl' : mapFace π rl ∈ S.faces := by
    rw [hF]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨rl, hrl, rfl⟩))
  have hdl' : pD π d ∈ faceCycle (mapFace π rl) := by
    rw [faceCycle_map]; exact List.mem_map_of_mem hdl
  refine ⟨lam, KState.faceIdOfDart_eq hs hsh hrl hl hdl, ?_⟩
  exact KState.faceIdOfDart_eq hS hSh hrl' (lam := π lam) (T := T.map π)
    (by simp [mapFace, hl]) hdl'

theorem vt_sideDart (ζ : ℕ → Step) {i k : ℕ} (hik : i ≤ k) (σ : Bool) :
    (stageN ζ k).vt (2 * lamId ζ i + if σ then 1 else 0) = endId ζ i σ := by
  rw [endId_eq_edge_ends ζ hik σ]
  cases σ
  · simpa using vt_fwd (stageN ζ k) (lamId ζ i)
  · simpa using vt_bwd (stageN ζ k) (lamId ζ i)

/-- The transport of the plane face time from a stage `(a, N)` in which the dart of `λ_{a+i}` is not on
the outer cycle (also when `λ_{a+i}` is still a missing edge of that stage). -/
theorem faceSide_of_stage (ξ : ℤ → Step) (a : ℤ) (N i : ℕ) (σ : Bool)
    (hi : lamId (shiftSeq ξ a) i < (stage ξ a N).E.length)
    (hno : 2 * lamId (shiftSeq ξ a) i + (if σ then 1 else 0) ∉ (stage ξ a N).outerCycle) :
    faceSidePlane ξ (a + (i : ℤ)) σ =
      faceT ξ a N (2 * lamId (shiftSeq ξ a) i + if σ then 1 else 0) := by
  set d := 2 * lamId (shiftSeq ξ a) i + (if σ then 1 else 0) with hd
  have hdlt : d < 2 * (stage ξ a N).E.length := by rw [hd]; split_ifs <;> omega
  obtain ⟨f, hf1, -⟩ := Loc.faceId_transport (good_stage ξ a N) (good_stage ξ a N)
    (facesShape_stageN _ _) (facesShape_stageN _ _) (loc_stageN_ext (shiftSeq ξ a) le_rfl) hdlt hno
  rw [faceSidePlane_eq]
  apply evLimBot_of_eventually
  filter_upwards [eventually_le_atBot a] with a' ha'
  rw [if_pos (by omega)]
  set δ := (a - a').toNat with hδ
  have hζ : ∀ n, shiftSeq ξ a' (δ + n) = shiftSeq ξ a n := fun n => shiftSeq_shift ξ ha' n
  obtain ⟨π, ψ, hE, -, hall⟩ := emb_lamId_eq (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a') δ hζ N
  have hLoc := hE.loc
  obtain ⟨f', hf1', hf2'⟩ := Loc.faceId_transport (good_stage ξ a N) (good_stageN (shiftSeq ξ a') (δ + N))
    (facesShape_stageN _ _) (facesShape_stageN _ _) hLoc hdlt hno
  have hpd : pD π d = 2 * lamId (shiftSeq ξ a') (δ + i) + (if σ then 1 else 0) := by
    rw [hd]
    have h1 := hall i hi
    cases σ
    · simp only [Bool.false_eq_true, if_false, add_zero]; rw [pD_fwd, h1]
    · simp only [if_true]; rw [pD_bwd, h1]
  rw [hpd] at hf2'
  have hff : f' = f := by
    have : faceIdOfDart (stage ξ a N) d = some f := hf1
    have h2 : faceIdOfDart (stageN (shiftSeq ξ a) N) d = some f' := hf1'
    rw [show faceIdOfDart (stage ξ a N) d = faceIdOfDart (stageN (shiftSeq ξ a) N) d from rfl] at this
    rw [this] at h2
    exact (Option.some.inj h2).symm
  subst hff
  -- the face id is an active edge
  obtain ⟨rl, hrl, hdl, hhd⟩ := faceIdOfDart_spec hf1
  obtain ⟨j, hjN, hFj⟩ := faces_time (shiftSeq ξ a) N rl hrl
  have hfj : f' = lamId (shiftSeq ξ a) j := by
    have := hFj.2.2.1; rw [hhd] at this; exact Option.some.inj this
  subst hfj
  have hjj : lamId (shiftSeq ξ a') (δ + j) = π (lamId (shiftSeq ξ a) j) := (hall j (lamId_lt_ext _ hjN)).symm
  have e1 : faceT ξ a N d = some (a + (j : ℤ)) := by
    unfold faceT
    rw [show faceIdOfDart (stage ξ a N) d = some (lamId (shiftSeq ξ a) j) from hf1]
    simp [edgeTime_lamId (shiftSeq ξ a) hjN]
  have hk : ∀ k, δ + N ≤ k → faceT ξ a' k (sideDart ξ a' (a + i) σ) = some (a + (j : ℤ)) := by
    intro k hk
    have hLoc2 := loc_comp_id hLoc (loc_stageN_ext (shiftSeq ξ a') hk)
    obtain ⟨f2, hf21, hf22⟩ := Loc.faceId_transport (good_stage ξ a N)
      (good_stageN (shiftSeq ξ a') k) (facesShape_stageN _ _) (facesShape_stageN _ _) hLoc2 hdlt hno
    have hsd : sideDart ξ a' (a + i) σ = pD π d := by
      rw [hpd]; unfold sideDart
      congr 3
      omega
    rw [hsd]
    have : f2 = lamId (shiftSeq ξ a) j := by
      have h2 : faceIdOfDart (stageN (shiftSeq ξ a) N) d = some f2 := hf21
      have h1 : faceIdOfDart (stageN (shiftSeq ξ a) N) d = some (lamId (shiftSeq ξ a) j) := hf1
      rw [h1] at h2; exact (Option.some.inj h2).symm
    subst this
    unfold faceT
    rw [show faceIdOfDart (stage ξ a' k) (pD π d) = some (π (lamId (shiftSeq ξ a) j)) from hf22,
      ← hjj]
    rw [Option.bind_some, edgeTime_lamId (shiftSeq ξ a') (show δ + j ≤ k by omega)]
    show some (a' + ((δ + j : ℕ) : ℤ)) = some (a + (j : ℤ))
    congr 1
    push_cast
    omega
  rw [e1]
  apply evLim_of_eventually
  rw [eventually_atTop]
  exact ⟨δ + N, hk⟩

end BipolarBusemann

end
