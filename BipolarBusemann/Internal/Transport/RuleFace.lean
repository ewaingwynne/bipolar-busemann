module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleCreate

/-!
# Values of `phi` created by a face step (packet LL-T1)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem rl_stepFace_outer (s : KState) (x y : ℕ) :
    (s.stepFace x y).outerCycle = (s.UL.take (fj s x)).map (2 * ·) ++
      (2 * (s.E.length + fm s x) :: ((List.range y).map
        (fun i => s.E.length + fm s x + 1 + i)).map (2 * ·)) ++
      (s.UR.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1)) ++
      ((List.range (fm s x)).map (fun i => s.E.length + i)).reverse.map (2 * · + 1) := by
  simp only [outerCycle, stepFace_UL, stepFace_UR, stepFace_LR, stepFace_LL,
    List.map_append, List.reverse_append, List.map_reverse, List.append_assoc, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]

theorem rl_take_split {l : List ℕ} {j g : ℕ} (hj : j ≤ l.length) (h0 : 0 < j)
    (hg : l[j - 1]? = some g) : ∃ X, l.take j = X ++ [g] := by
  refine ⟨(l.take j).dropLast, ?_⟩
  have hl : (l.take j).length = j := by simp; omega
  have hne : l.take j ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  have hlast : (l.take j).getLast? = some g := by
    rw [List.getLast?_eq_getElem?, hl, List.getElem?_take]
    simpa [show j - 1 < j by omega] using hg
  have := List.dropLast_append_getLast hne
  rw [List.getLast?_eq_some_iff] at hlast
  obtain ⟨ys, hys⟩ := hlast
  rw [hys]; simp

/-- Face step: the last kept dart `2g` of `UL` points to the new active dart. -/
theorem rl_stepFace_phi?_lastP {s : KState} (hs : Inv s) (x y : ℕ) {g u : ℕ} (hj : 0 < fj s x)
    (hg : s.UL[fj s x - 1]? = some g) (hu : s.UL[fj s x]? = some u) :
    s.phi? (2 * g) = some (2 * u) ∧
      (s.stepFace x y).phi? (2 * g) = some (2 * (s.E.length + fm s x)) := by
  have hnd0 := rl_nodup hs
  have hnd1 := rl_nodup (hs.stepFace x y)
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.wf.ne
  have hjl : fj s x < s.UL.length := faceJ_lt x hk
  obtain ⟨X, hX⟩ := rl_take_split hjl.le hj hg
  have hdrop : s.UL.drop (fj s x) = u :: (s.UL.drop (fj s x)).tail := by
    rw [List.drop_eq_getElem_cons hjl]
    simp only [List.getElem?_eq_getElem hjl, Option.some.injEq] at hu
    rw [hu]; simp
  obtain ⟨D, hD⟩ : ∃ D, s.UL.drop (fj s x) = u :: D := ⟨_, hdrop⟩
  have hOc : s.outerCycle ∈ s.cycles := by simp [cycles]
  have hO'c : (s.stepFace x y).outerCycle ∈ (s.stepFace x y).cycles := by simp [cycles]
  have hnodO : s.outerCycle.Nodup := (List.nodup_flatten.mp hnd0).1 _ hOc
  have hnodO' : (s.stepFace x y).outerCycle.Nodup := (List.nodup_flatten.mp hnd1).1 _ hO'c
  have hsplit := outerCycle_split s (fj s x)
  have hO : s.outerCycle = X.map (2 * ·) ++ 2 * g :: 2 * u :: (D.map (2 * ·) ++
      (s.UR.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1))) := by
    rw [hsplit, hX, hD]; simp [List.append_assoc]
  have hO' : (s.stepFace x y).outerCycle = X.map (2 * ·) ++ 2 * g :: 2 * (s.E.length + fm s x) ::
      (((List.range y).map (fun i => s.E.length + fm s x + 1 + i)).map (2 * ·) ++
      (s.UR.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1)) ++
      ((List.range (fm s x)).map (fun i => s.E.length + i)).reverse.map (2 * · + 1)) := by
    rw [rl_stepFace_outer, hX]; simp [List.append_assoc]
  constructor
  · rw [rl_phi?_of_mem hnd0 hOc (by rw [hO]; simp), CycPart.rl_nxt_pair hnodO hO]
  · rw [rl_phi?_of_mem hnd1 hO'c (by rw [hO']; simp), CycPart.rl_nxt_pair hnodO' hO']

/-- Face step with `fm = 0`: the dart `2 lam + 1` of the new active edge is followed by the first dart of the
consumed block. -/
theorem rl_stepFace_phi?_lam1 {s : KState} (hs : Inv s) (x y : ℕ) (hm : fm s x = 0) {u : ℕ}
    (hu : s.UL[fj s x]? = some u) :
    (s.stepFace x y).phi? (2 * (s.E.length + fm s x) + 1) = some (2 * u) := by
  have hnd1 := rl_nodup (hs.stepFace x y)
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.wf.ne
  have hjl : fj s x < s.UL.length := faceJ_lt x hk
  have hdrop : s.UL.drop (fj s x) = u :: (s.UL.drop (fj s x)).tail := by
    rw [List.drop_eq_getElem_cons hjl]
    simp only [List.getElem?_eq_getElem hjl, Option.some.injEq] at hu
    rw [hu]; simp
  obtain ⟨D, hD⟩ : ∃ D, s.UL.drop (fj s x) = u :: D := ⟨_, hdrop⟩
  have hF : faceCycle ((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x),
      (s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) =
      2 * u :: (D.map (2 * ·) ++ ((List.range y).map
        (fun i => s.E.length + fm s x + 1 + i)).reverse.map (2 * · + 1)) ++
        [2 * (s.E.length + fm s x) + 1] := by
    unfold faceCycle
    rw [hD, hm]
    simp [List.append_assoc]
  have hFc : faceCycle ((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x),
      (s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) ∈
      (s.stepFace x y).cycles := by
    rw [cycles, stepFace_faces]
    exact List.mem_cons_of_mem _ (by simp [List.mem_map])
  have hnodF := (List.nodup_flatten.mp hnd1).1 _ hFc
  rw [rl_phi?_of_mem hnd1 hFc (by rw [hF]; simp)]
  rw [CycPart.rl_nxt_last hnodF hF]

end KState

end BipolarBusemann

end
