module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasRegionStage
public import BipolarBusemann.Internal.Section4.HatPrimeStubFace

/-!
# HREG-S2, part 3: the recorded faces of the past stage are the plane faces of index `≤ 0` (S2e)

* `faceIdOfDart_stage_restrict`: a face of a later stage of the same run whose creating step is at most `N` is
  recorded, with the same darts, in `stageN ζ N` (the face list is append-only, `faces_extend`).
* `stage_face_conv`: a recorded face of `stageN (shiftSeq ξ a) N` on a side of the edge with id `lamId i` is the
  plane face of that side of `λ_{a+i}`, created at a step `≤ N`.
* `stage_face_of_plane`, `ae_stage_face` (S2e): a plane face of index `≤ 0` on a side of `λ_t` is recorded in the
  past stage `m_{a,0}` for all sufficiently negative `a`.
* `ae_stage_face_conv` (S2e, converse): for `t ≤ 0` and every `a ≤ t`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter KState Internal.Section4 Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- A face of a later stage created by a step `j ≤ N` is recorded in the stage `N`. -/
theorem faceIdOfDart_stage_restrict (ζ : ℕ → Step) {N k d j : ℕ} (hNk : N ≤ k) (hj : j ≤ N)
    (h : faceIdOfDart (stageN ζ k) d = some (lamId ζ j)) :
    faceIdOfDart (stageN ζ N) d = some (lamId ζ j) := by
  obtain ⟨G, hG, hGt⟩ := faces_extend ζ hNk
  unfold faceIdOfDart at h ⊢
  rw [hG, List.find?_append] at h
  cases hf : (stageN ζ N).faces.find? (fun rl => decide (d ∈ KState.faceCycle rl)) with
  | some rl => rw [hf] at h; simpa using h
  | none =>
    rw [hf] at h
    simp only [Option.none_or] at h
    obtain ⟨rl, hrl, hhd⟩ := Option.bind_eq_some_iff.mp h
    have hmem := List.mem_of_find?_eq_some hrl
    obtain ⟨i, hNi, -, hF⟩ := hGt rl hmem
    have := hF.2.2.1
    rw [hhd] at this
    have := lamId_inj ζ (Option.some.inj this)
    omega

/-- A recorded face of a stage is the plane face, created at a step of the stage. -/
theorem stage_face_conv (ξ : ℤ → Step) (a : ℤ) {N i f : ℕ} (σ : Bool)
    (h : faceIdOfDart (stageN (shiftSeq ξ a) N) (2 * lamId (shiftSeq ξ a) i + if σ then 1 else 0) =
      some f) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ f = lamId (shiftSeq ξ a) j ∧
      faceSidePlane ξ (a + (i : ℤ)) σ = some (a + (j : ℤ)) := by
  obtain ⟨rl, hrl, hd, hhd⟩ := faceIdOfDart_spec h
  obtain ⟨j, hjN, hF⟩ := faces_time (shiftSeq ξ a) N rl hrl
  have hf : f = lamId (shiftSeq ξ a) j := by
    have := hF.2.2.1
    rw [hhd] at this
    exact Option.some.inj this
  refine ⟨j, hF.1, hjN, hf, ?_⟩
  have hK : N ≤ max N i := le_max_left _ _
  have h' := Internal.Section4.faceIdOfDart_mono (shiftSeq ξ a) hK h
  refine Internal.Section4.faceSidePlane_of_stage ξ a (le_max_right N i) σ ?_
  unfold faceIdx lamDart
  rw [h', hf]
  exact edgeTime_lamId (shiftSeq ξ a) (hjN.trans hK)

/-- **S2e** for one sequence: a plane face of index `≤ 0` is recorded in the past stage. -/
theorem stage_face_of_plane {η : ℤ → Step} {t j : ℤ} {b : Bool} (hj : j ≤ 0)
    (h : faceSidePlane η t b = some j) : ∀ᶠ a in atBot,
      faceIdOfDart (stage η a (-a).toNat)
          (2 * lamId (shiftSeq η a) (t - a).toNat + if b then 1 else 0) =
        some (lamId (shiftSeq η a) (j - a).toNat) := by
  filter_upwards [faceSide_eventually h, eventually_le_atBot (0 : ℤ)] with a ha ha0
  obtain ⟨hat, hk⟩ := ha
  obtain ⟨k, hk1, hk2⟩ := (hk.and (eventually_ge_atTop (-a).toNat)).exists
  rw [faceT_eq] at hk1
  cases hfi : faceIdx (shiftSeq η a) k (sideDart η a t b) with
  | none => rw [hfi] at hk1; simp at hk1
  | some j' =>
  rw [hfi] at hk1
  have hjj : a + (j' : ℤ) = j := by simpa using hk1
  unfold faceIdx at hfi
  obtain ⟨f, hf, hfe⟩ := Option.bind_eq_some_iff.mp hfi
  obtain ⟨-, hlam⟩ := edgeTime_some (shiftSeq η a) hfe
  have e1 : (j - a).toNat = j' := by omega
  rw [e1]
  rw [← hlam] at hf
  exact faceIdOfDart_stage_restrict (shiftSeq η a) hk2 (by omega) hf

/-- **S2e.** -/
theorem ae_stage_face (W : Weights) : ∀ᵐ η ∂W.lawZ, ∀ (t : ℤ) (b : Bool) (j : ℤ), j ≤ 0 →
    faceSidePlane η t b = some j → ∀ᶠ a in atBot,
      faceIdOfDart (stage η a (-a).toNat)
          (2 * lamId (shiftSeq η a) (t - a).toNat + if b then 1 else 0) =
        some (lamId (shiftSeq η a) (j - a).toNat) :=
  Eventually.of_forall fun _ _ _ _ hj h => stage_face_of_plane hj h

/-- **S2e, converse** for one sequence, for every start `a ≤ t`. -/
theorem stage_face_conv_past (η : ℤ → Step) {t a : ℤ} (hat : a ≤ t) (b : Bool) {f : ℕ}
    (h : faceIdOfDart (stage η a (-a).toNat)
      (2 * lamId (shiftSeq η a) (t - a).toNat + if b then 1 else 0) = some f) :
    ∃ j, j ≤ 0 ∧ faceSidePlane η t b = some j ∧ f = lamId (shiftSeq η a) (j - a).toNat := by
  obtain ⟨j, hj1, hjN, hf, hfs⟩ := stage_face_conv η a b h
  have e1 : a + (((t - a).toNat : ℕ) : ℤ) = t := by omega
  rw [e1] at hfs
  refine ⟨a + (j : ℤ), ?_, hfs, ?_⟩
  · by_cases ha : a ≤ 0
    · omega
    · have : (-a).toNat = 0 := by omega
      omega
  · have : (a + (j : ℤ) - a).toNat = j := by omega
    rw [this]; exact hf

/-- **S2e, converse.** -/
theorem ae_stage_face_conv (W : Weights) : ∀ᵐ η ∂W.lawZ, ∀ (t : ℤ) (b : Bool), ∀ᶠ a in atBot,
    ∀ f, faceIdOfDart (stage η a (-a).toNat)
        (2 * lamId (shiftSeq η a) (t - a).toNat + if b then 1 else 0) = some f →
      ∃ j, j ≤ 0 ∧ faceSidePlane η t b = some j ∧ f = lamId (shiftSeq η a) (j - a).toNat := by
  refine Eventually.of_forall fun η t b => ?_
  filter_upwards [eventually_le_atBot t] with a hat f hf
  exact stage_face_conv_past η hat b hf

end BipolarBusemann

end
