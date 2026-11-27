module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelLStep
public import BipolarBusemann.Internal.KMSW.GlueStepBase

/-!
# Lemma 2.13, boundaries: the left selector (KL), the invariant `LQ` (packet IN3)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- A face step turns a non-last consumed edge `g` into an edge whose `phi` is an even (forward) dart,
inside the new face. -/
theorem face_next_even {s : KState} (hs : Good s) (x y : ℕ) {g : ℕ}
    (hgD : g ∈ s.UL.drop (fj s x)) (hga : g ≠ s.active) :
    ∃ g2, (s.stepFace x y).phi? (2 * g) = some (2 * g2) ∧ 2 * g ∉ (s.stepFace x y).outerCycle := by
  have hnd1 := rl_nodup (hs.inv.stepFace x y)
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.inv.wf.ne
  have hj : fj s x < s.UL.length := faceJ_lt x hk
  obtain ⟨A, R, hAR⟩ := List.append_of_mem hgD
  obtain ⟨g2, B, hR⟩ : ∃ g2 B, R = g2 :: B := by
    cases R with
    | nil =>
      exfalso
      have h1 := rl_drop_last hs.inv hj
      rw [hAR] at h1
      simp at h1
      exact hga h1
    | cons a B => exact ⟨a, B, rfl⟩
  subst hR
  have hF : faceCycle ((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x),
      (s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) =
      (((List.range (fm s x)).map (fun i => s.E.length + i)).map (2 * ·) ++ A.map (2 * ·)) ++
        2 * g :: 2 * g2 :: (B.map (2 * ·) ++ ((s.E.length + fm s x) ::
          (List.range y).map (fun i => s.E.length + fm s x + 1 + i)).reverse.map (2 * · + 1)) := by
    unfold faceCycle
    rw [hAR]
    simp [List.map_append, List.append_assoc]
  have hFc : faceCycle ((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x),
      (s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) ∈
      (s.stepFace x y).cycles := by
    rw [cycles, stepFace_faces]
    exact List.mem_cons_of_mem _ (by simp [List.mem_map])
  have hnodF := (List.nodup_flatten.mp hnd1).1 _ hFc
  have hmem : 2 * g ∈ faceCycle ((List.range (fm s x)).map (fun i => s.E.length + i) ++
      s.UL.drop (fj s x), (s.E.length + fm s x) ::
        (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) := by
    rw [hF]; simp
  refine ⟨g2, ?_, ?_⟩
  · rw [rl_phi?_of_mem hnd1 hFc hmem, CycPart.rl_nxt_pair hnodF hF]
  · exact face_not_outer (hs.step (Step.face x y)) (l := _)
      (by show _ ∈ (s.stepFace x y).faces.map faceCycle
          rw [stepFace_faces]; simp [List.mem_map]) _ hmem

end KState

end BipolarBusemann

end
