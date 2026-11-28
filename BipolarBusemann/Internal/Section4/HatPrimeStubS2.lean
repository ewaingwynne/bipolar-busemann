module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeStubUL

/-!
# `bh_hatMap'`, stubs, part 4: completeness of the images (packet BH4)

`stub_S2`: an edge of the plane stage with time in `β_n^L` whose left face is already created in the stage is the
image of an edge of the stage of `M_{n,∞}`: its left face is created after time `n`, hence is the image of a face
of `M_{n,∞}` (`mapped_cycle_eq`), and the edges of the image face are images.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- The image of the face recorded at the step `t` of the smaller stage has the same cycle as the face recorded at
the step `δ + t` of the larger stage. -/
theorem mapped_cycle_eq {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) {K t x y : ℕ}
    (hz : ζ t = Step.face x y) (ht : t + 1 ≤ K) {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ K) (stageN ζ' (δ + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId ζ t') = lamId ζ' (δ + t')) :
    KState.faceCycle (mapFace π (newFace (stageN ζ t) x y)) =
      KState.faceCycle (newFace (stageN ζ' (δ + t)) x y) := by
  have hS := good_stageN ζ' (δ + K)
  have hz' : ζ' (δ + t) = Step.face x y := by rw [hζ]; exact hz
  have hrl : newFace (stageN ζ t) x y ∈ (stageN ζ K).faces :=
    (stage_faces_prefix ζ ht).subset (newFace_mem hz)
  obtain ⟨F, hFS⟩ := hV.emb.faces
  have hrl' : mapFace π (newFace (stageN ζ t) x y) ∈ (stageN ζ' (δ + K)).faces := by
    rw [hFS]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hrl, rfl⟩)
  have hrl'' : newFace (stageN ζ' (δ + t)) x y ∈ (stageN ζ' (δ + K)).faces :=
    (stage_faces_prefix ζ' (show δ + t + 1 ≤ δ + K by omega)).subset (newFace_mem hz')
  have hl : lamId ζ (t + 1) = (stageN ζ t).E.length + KState.fm (stageN ζ t) x := lamId_face hz
  have hl' : lamId ζ' (δ + t + 1) = (stageN ζ' (δ + t)).E.length + KState.fm (stageN ζ' (δ + t)) x :=
    lamId_face hz'
  have hT1 : (mapFace π (newFace (stageN ζ t) x y)).2 =
      lamId ζ' (δ + t + 1) :: (List.map (fun i => (stageN ζ t).E.length +
        KState.fm (stageN ζ t) x + 1 + i) (List.range y)).map π := by
    have := hlam (t + 1) ht
    rw [show δ + t + 1 = δ + (t + 1) by omega, ← this]
    simp [mapFace, newFace, hl]
  have hT2 : (newFace (stageN ζ' (δ + t)) x y).2 = lamId ζ' (δ + t + 1) ::
      (List.range y).map (fun i => (stageN ζ' (δ + t)).E.length +
        KState.fm (stageN ζ' (δ + t)) x + 1 + i) := by
    simp [newFace, hl']
  exact faceCycle_eq_of_mem hS hrl' hrl'' (d := 2 * lamId ζ' (δ + t + 1) + 1)
    (by rw [mem_faceCycle]; exact Or.inr ⟨_, by rw [hT1]; simp, rfl⟩)
    (by rw [mem_faceCycle]; exact Or.inr ⟨_, by rw [hT2]; simp, rfl⟩)

/-- **S2.** -/
theorem stub_S2 {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ K) (stageN ζ' (δ + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId ζ t') = lamId ζ' (δ + t')) {i' f : ℕ}
    (hid : faceIdOfDart (stageN ζ' (δ + K)) (lamDart ζ' i' false) = some f)
    (hfd : ∃ j, f = lamId ζ' j ∧ δ < j) :
    ∃ e, e < (stageN ζ K).E.length ∧ lamId ζ' i' = π e := by
  obtain ⟨rl, hrl, hd, hhd⟩ := faceIdOfDart_spec hid
  obtain ⟨τ, x, y, hτK, hz', rfl⟩ := face_origin ζ' (δ + K) rl hrl
  have hhead := newFace_head hz'
  rw [hhd] at hhead
  have hf := Option.some.inj hhead
  -- the creation step is at least `δ`
  have hτ : δ ≤ τ := by
    obtain ⟨j, hj, hδj⟩ := hfd
    have := lamId_inj ζ' (hf.symm.trans hj)
    omega
  obtain ⟨t, rfl⟩ : ∃ t, τ = δ + t := ⟨τ - δ, by omega⟩
  have hz : ζ t = Step.face x y := by rw [← hζ]; exact hz'
  have hc := mapped_cycle_eq δ hζ hz (show t + 1 ≤ K by omega) hV hlam
  rw [← hc] at hd
  unfold lamDart at hd
  simp only [Bool.false_eq_true, ite_false, add_zero] at hd
  rw [mem_faceCycle] at hd
  have hwf := (good_stageN ζ K).inv.wf
  have hrlK : newFace (stageN ζ t) x y ∈ (stageN ζ K).faces :=
    (stage_faces_prefix ζ (show t + 1 ≤ K by omega)).subset (newFace_mem hz)
  rcases hd with ⟨a, ha, h⟩ | ⟨b, hb, h⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact ⟨e, hwf.face_lt hrlK e (by simp [he]), by omega⟩
  · omega

end BipolarBusemann.Internal.Section4

end
