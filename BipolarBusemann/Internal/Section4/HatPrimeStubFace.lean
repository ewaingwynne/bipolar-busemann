module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeBall
public import BipolarBusemann.Internal.Section4.HalfPlane

/-!
# `bh_hatMap'`, stubs, part 1: faces of lower-left stubs (packet BH4)

* `faceIdx_mono`: a recorded face index persists in later stages.
* `faceSidePlane_of_stage`: a face index at one stage of the run from `a` fixes the plane face of that edge.
* `face_dart_fwd`: a dart of the face recorded by a face step of the smaller stage is, under the embedding,
  a dart of the same face of the larger stage.
* `stub_data`: an edge of a stage which is missing and not an active edge is a lower-left stub created by a
  face step.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant

theorem faceIdOfDart_mono (ζ : ℕ → Step) {K K' d f : ℕ} (hK : K ≤ K')
    (h : faceIdOfDart (stageN ζ K) d = some f) : faceIdOfDart (stageN ζ K') d = some f := by
  obtain ⟨c, hc⟩ := stage_faces_prefix ζ hK
  unfold faceIdOfDart at h ⊢
  cases hf : (stageN ζ K).faces.find? (fun rl => decide (d ∈ KState.faceCycle rl)) with
  | none => rw [hf] at h; simp at h
  | some rl =>
    rw [hf] at h
    rw [← hc, List.find?_append, hf]
    simpa using h

theorem faceIdx_mono (ζ : ℕ → Step) {K K' d j : ℕ} (hK : K ≤ K') (h : faceIdx ζ K d = some j) :
    faceIdx ζ K' d = some j := by
  unfold faceIdx at h ⊢
  obtain ⟨f, hf, hj⟩ := Option.bind_eq_some_iff.mp h
  rw [faceIdOfDart_mono ζ hK hf]
  exact edgeTime_mono ζ hj hK

/-- A face index at one stage of the run from `a` fixes the plane face of that edge. -/
theorem faceSidePlane_of_stage (ξ : ℤ → Step) (a : ℤ) {i' K0 j : ℕ} (hi' : i' ≤ K0) (σ : Bool)
    (h : faceIdx (shiftSeq ξ a) K0 (lamDart (shiftSeq ξ a) i' σ) = some j) :
    faceSidePlane ξ (a + i') σ = some (a + (j : ℤ)) := by
  rw [faceSidePlane_eq]
  apply evLimBot_of_eventually
  filter_upwards [eventually_le_atBot a] with a' ha'
  rw [if_pos (show a' ≤ a + (i' : ℤ) by omega)]
  apply evLim_of_eventually
  rw [eventually_atTop]
  refine ⟨(a - a').toNat + K0, fun K' hK' => ?_⟩
  obtain ⟨K, rfl⟩ : ∃ K, K' = (a - a').toNat + K := ⟨K' - (a - a').toNat, by omega⟩
  have hK : K0 ≤ K := by omega
  have hfx := faceIdx_mono _ hK h
  have hf2 := face_fwd (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a') (a - a').toNat
    (fun m => shiftSeq_shift ξ ha' m) (le_trans hi' hK) σ hfx
  rw [faceT_eq]
  have hsd : sideDart ξ a' (a + i') σ = lamDart (shiftSeq ξ a') ((a - a').toNat + i') σ := by
    unfold sideDart lamDart
    congr 3
    omega
  rw [hsd, hf2]
  show (some (a' + (((a - a').toNat + j : ℕ) : ℤ)) : Option ℤ) = some (a + (j : ℤ))
  congr 1
  omega

/-- A dart of the face recorded by the face step `t` of the smaller stage lies, after the embedding, on the
face of the larger stage created at the step `δ + t`. -/
theorem face_dart_fwd {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) {K t x y : ℕ}
    (hz : ζ t = Step.face x y) (ht : t + 1 ≤ K) {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ K) (stageN ζ' (δ + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId ζ t') = lamId ζ' (δ + t')) {d : ℕ}
    (hd : d ∈ KState.faceCycle (newFace (stageN ζ t) x y)) :
    faceIdx ζ' (δ + K) (pD π d) = some (δ + (t + 1)) := by
  have hS := good_stageN ζ' (δ + K)
  have hrl : newFace (stageN ζ t) x y ∈ (stageN ζ K).faces :=
    (stage_faces_prefix ζ ht).subset (newFace_mem hz)
  obtain ⟨F, hFS⟩ := hV.emb.faces
  have hrl' : mapFace π (newFace (stageN ζ t) x y) ∈ (stageN ζ' (δ + K)).faces := by
    rw [hFS]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hrl, rfl⟩)
  have hd' : pD π d ∈ KState.faceCycle (mapFace π (newFace (stageN ζ t) x y)) := by
    rw [mem_faceCycle] at hd ⊢
    rcases hd with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Or.inl ⟨π a, List.mem_map.mpr ⟨a, ha, rfl⟩, pD_fwd π a⟩
    · exact Or.inr ⟨π b, List.mem_map.mpr ⟨b, hb, rfl⟩, pD_bwd π b⟩
  have hl : lamId ζ (t + 1) = (stageN ζ t).E.length + KState.fm (stageN ζ t) x := lamId_face hz
  have hid : faceIdOfDart (stageN ζ' (δ + K)) (pD π d) = some (lamId ζ' (δ + (t + 1))) := by
    rw [← hlam (t + 1) ht]
    refine faceIdOfDart_eq hS (facesShape_stageN ζ' (δ + K)) hrl'
      (lam := π (lamId ζ (t + 1))) (T := (List.map (fun i => (stageN ζ t).E.length +
        KState.fm (stageN ζ t) x + 1 + i) (List.range y)).map π) ?_ hd'
    simp [mapFace, newFace, hl]
  unfold faceIdx
  rw [hid]
  simp only [Option.bind_some]
  exact edgeTime_lamId ζ' (by omega)

theorem cr_exists (ζ : ℕ → Step) : ∀ K e, e < (stageN ζ K).E.length → ∃ T ≤ K, Cr ζ T e := by
  intro K
  induction K with
  | zero => intro e he; exact ⟨0, le_rfl, he, Or.inl rfl⟩
  | succ K ih =>
    intro e he
    by_cases h : e < (stageN ζ K).E.length
    · obtain ⟨T, hT, hc⟩ := ih e h
      exact ⟨T, by omega, hc⟩
    · exact ⟨K + 1, le_rfl, cr_succ (by omega) he⟩

/-- A missing edge of a stage which is not an active edge is a lower-left stub of a face step. -/
theorem stub_data {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {K e : ℕ}
    (he : e < (stageN ζ K).E.length) (hna : ¬ IsActiveEdge ζ e) :
    ∃ t x y, ζ t = Step.face x y ∧ t + 1 ≤ K ∧ (stageN ζ t).E.length ≤ e ∧
      e < (stageN ζ t).E.length + KState.fm (stageN ζ t) x := by
  obtain ⟨T, hTK, hc⟩ := cr_exists ζ K e he
  rcases cr_cases hc with h | ⟨t, x, y, rfl, hz, h⟩
  · exact absurd ⟨T, h.symm⟩ hna
  · refine ⟨t, x, y, hz, hTK, ?_⟩
    rcases h with h | h
    · exfalso
      simp only [newFace, List.mem_cons, List.mem_map, List.mem_range] at h
      rcases h with h | ⟨a, ha, h⟩
      · exact hna ⟨t + 1, by rw [h, lamId_face hz]⟩
      · have hs : stageN ζ (t + 1) = (stageN ζ t).stepFace x y := by
          rw [stageN_succ413, hz]; rfl
        have hUR : e ∈ (stageN ζ (t + 1)).UR := by
          rw [hs, stepFace_UR]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, h⟩)
        obtain ⟨A, B, hAB⟩ := List.append_of_mem hUR
        exact hna (ur_active hR A.length (t + 1) A B e hAB rfl)
    · exact h

end BipolarBusemann.Internal.Section4

end
