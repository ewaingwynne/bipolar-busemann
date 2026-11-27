module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.StraddleBeta

/-!
# Lemma 2.13, submap: the face of a face step (packet IN6)

If `ξ j` is a face step then the face `j` is on the left of `λ_{j-1}` and on the right of `λ_j`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Ball

theorem stage_one_face (ζ : ℕ → Step) {x y : ℕ} (hz : ζ 0 = Step.face x y) :
    ∃ rl ∈ (stageN ζ 1).faces, 0 ∈ rl.1 ∧ lamId ζ 1 ∈ rl.2 := by
  have h1 : stageN ζ 1 = KState.init.stepFace x y := by
    show KState.init.step (ζ 0) = _
    rw [hz]; rfl
  have hlam : lamId ζ 1 = KState.init.E.length + fm KState.init x := by
    rw [lamId_succ]
    show (KState.init.step (ζ 0)).active = _
    rw [hz]; exact active_stepFace _ x y
  have hfj : fj KState.init x = 0 := by
    unfold fj faceJ; simp [KState.init]
  refine ⟨((List.range (fm KState.init x)).map (fun i => KState.init.E.length + i) ++
      KState.init.UL.drop (fj KState.init x), (KState.init.E.length + fm KState.init x) ::
        (List.range y).map (fun i => KState.init.E.length + fm KState.init x + 1 + i)), ?_, ?_, ?_⟩
  · rw [h1, stepFace_faces]; exact List.mem_singleton_self _
  · show 0 ∈ _ ++ _
    rw [hfj]
    simp [KState.init]
  · rw [hlam]; exact List.mem_cons_self

/-- The left face of `λ_{j-1}` is the face step `j`. -/
theorem faceLeftOf_pred {ξ : ℤ → Step} {j : ℤ} (hj : ξ j ≠ Step.east) : faceLeftOf ξ (j - 1) = some j := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, ξ j = Step.face x y := by
    cases h : ξ j with
    | east => exact absurd h hj
    | face x y => exact ⟨x, y, rfl⟩
  have hz : shiftSeq ξ (j - 1) 0 = Step.face x y := by
    unfold shiftSeq; rw [show j - 1 + ((0 : ℕ) : ℤ) + 1 = j by simp]; exact hxy
  obtain ⟨rl, hrl, h0, -⟩ := stage_one_face _ hz
  have hd : 2 * lamId (shiftSeq ξ (j - 1)) 0 ∈ faceCycle rl := by
    refine mem_faceCycle.mpr (Or.inl ⟨0, h0, ?_⟩)
    have : lamId (shiftSeq ξ (j - 1)) 0 = 0 := by simp [lamId, stageN, KState.init, active]
    rw [this]
  have hgood := good_stage ξ (j - 1) 1
  have hno := faceCycle_not_outer hgood hrl hd
  have hlt : lamId (shiftSeq ξ (j - 1)) 0 < (stage ξ (j - 1) 1).E.length :=
    lamId_lt_ext _ (Nat.zero_le 1) |>.trans_le le_rfl
  have hdlt : 2 * lamId (shiftSeq ξ (j - 1)) 0 + (if false then 1 else 0) <
      2 * (stage ξ (j - 1) 1).E.length := by simp; omega
  have hA := faceSide_of_stage ξ (j - 1) 1 0 false hlt (by simpa using hno)
  obtain ⟨j', hj'1, hj'⟩ := faceT_isSome_of_nonouter ξ (j - 1) 1 (d := 2 * lamId (shiftSeq ξ (j - 1)) 0)
    (by simpa using hdlt) hno
  have hL : faceLeftOf ξ (j - 1 + ((0 : ℕ) : ℤ)) = some (j - 1 + (j' : ℤ)) := by
    unfold faceLeftOf
    rw [hA]; simpa using hj'
  obtain ⟨ja, hja, hjj⟩ := faceIdx_of_faceT hj'
  have hge := (faceIdx_left hja).1
  have : j' = 1 := by omega
  subst this
  simpa using hL

/-- The right face of `λ_j` is the face step `j`. -/
theorem faceRightOf_self {ξ : ℤ → Step} {j : ℤ} (hj : ξ j ≠ Step.east) : faceRightOf ξ j = some j := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, ξ j = Step.face x y := by
    cases h : ξ j with
    | east => exact absurd h hj
    | face x y => exact ⟨x, y, rfl⟩
  have hz : shiftSeq ξ (j - 1) 0 = Step.face x y := by
    unfold shiftSeq; rw [show j - 1 + ((0 : ℕ) : ℤ) + 1 = j by simp]; exact hxy
  obtain ⟨rl, hrl, -, h1⟩ := stage_one_face _ hz
  have hd : 2 * lamId (shiftSeq ξ (j - 1)) 1 + 1 ∈ faceCycle rl :=
    mem_faceCycle.mpr (Or.inr ⟨_, h1, rfl⟩)
  have hgood := good_stage ξ (j - 1) 1
  have hno := faceCycle_not_outer hgood hrl hd
  have hlt : lamId (shiftSeq ξ (j - 1)) 1 < (stage ξ (j - 1) 1).E.length := lamId_lt _ _
  have hdlt : 2 * lamId (shiftSeq ξ (j - 1)) 1 + 1 < 2 * (stage ξ (j - 1) 1).E.length := by omega
  have hA := faceSide_of_stage ξ (j - 1) 1 1 true hlt (by simpa using hno)
  obtain ⟨j', hj'1, hj'⟩ := faceT_isSome_of_nonouter ξ (j - 1) 1 hdlt hno
  have hL : faceRightOf ξ (j - 1 + ((1 : ℕ) : ℤ)) = some (j - 1 + (j' : ℤ)) := by
    unfold faceRightOf
    rw [hA]; simpa using hj'
  obtain ⟨ja, hja, hjj⟩ := faceIdx_of_faceT hj'
  have hge := (faceIdx_right hja).2.1
  have : j' = 1 := by omega
  subst this
  simp at hL
  exact hL

end BipolarBusemann

end
