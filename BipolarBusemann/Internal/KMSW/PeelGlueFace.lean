module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelGlueEast

/-!
# The plan of `glue M' (face x y)` (packet K5a): face case

For `x + 1 ≤ |UL|` the glued map `glue M' (face x y)` has the new active edge `inr 0`; the face of its opposite
dart is the cycle `C ++ newB` of `glue_face_cycChains`, so `peel` is in case (c), reads `x`, `y` and the kept darts
off this cycle, and its plan has the shape required by `peel_glue_of_shape`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D]

section face

variable {M' : QMap D} (hM : M'.IsQ) {x y : ℕ} (hx : x + 1 ≤ M'.UL.length)

include hM hx

theorem glueN_face_ne : glueN M' (.face x y) ≠ 0 := by simp [glueN]

theorem glue_UL_face :
    (glue M' hM.noMissing (.face x y)).UL = (M'.UL.take (M'.UL.length - (x + 1))).map Sum.inl ++
      [Sum.inr ⟨0, by simp [glueN]⟩] := by
  obtain ⟨F, hF⟩ := newF_head (n := glueN M' (.face x y)) (by simp [glueN])
  show glueUL M' (.face x y) = _
  simp only [glueUL, hF]
  simp

theorem glue_alpha_face_inr (j : Fin (2 * glueN M' (.face x y))) :
    (glue M' hM.noMissing (.face x y)).B.toCombinatorialMap.edgeInv (Sum.inr j) =
      Sum.inr (KState.alphaPerm _ j) := rfl

open scoped Classical in
theorem plan_glue_face :
    GlueShape M' hM (.face x y) (plan (glue M' hM.noMissing (.face x y))) := by
  set G := glue M' hM.noMissing (.face x y) with hGdef
  have hn0 : glueN M' (.face x y) ≠ 0 := glueN_face_ne hM hx
  obtain ⟨F, hF⟩ := newF_head (n := glueN M' (.face x y)) hn0
  have hFlen : F.length = y := by
    have := newF_length (glueN M' (.face x y))
    rw [hF, List.length_cons] at this
    have h3 : glueN M' (.face x y) = y + 1 := rfl
    omega
  have hn1 : 1 < 2 * glueN M' (.face x y) := by simp [glueN]; omega
  have hn2 : 0 < 2 * glueN M' (.face x y) := by omega
  set z0 : Fin (2 * glueN M' (.face x y)) := ⟨0, hn2⟩ with hz0
  set z1 : Fin (2 * glueN M' (.face x y)) := ⟨1, hn1⟩ with hz1
  have hαz : KState.alphaPerm _ z0 = z1 := by
    apply Fin.ext; simp [hz0, hz1, KState.alphaPerm_val, KState.xor1_even 0]
  have hUL := glue_UL_face hM hx (y := y)
  have hl : G.UL.getLast? = some (Sum.inr z0) := by rw [hUL]; simp [hz0]
  rw [plan_eq_of_last hl]
  have hGφ : G.B.toCombinatorialMap.faceSucc = gluePhi M' (.face x y) := glueCM_faceSucc M' _
  obtain ⟨ch1, ch2⟩ := glue_face_cycChains hM.glueHyp hx (y := y)
  rw [← hGφ] at ch1 ch2
  set j := M'.UL.length - (x + 1) with hj
  set P := M'.UL.take j with hP
  set C := M'.UL.drop j with hC
  have hCl : C.length = x + 1 := by simp only [hC, List.length_drop, hj]; omega
  obtain ⟨c0, C', hC'⟩ : ∃ c0 C', C = c0 :: C' := by
    cases h : C with
    | nil => rw [h] at hCl; simp at hCl
    | cons c C' => exact ⟨c, C', rfl⟩
  have hCUL : ∀ c ∈ C, c ∈ M'.UL := fun c hc => List.mem_of_mem_drop hc
  have hαG : G.B.toCombinatorialMap.edgeInv (Sum.inr z0) = Sum.inr z1 := by
    rw [glue_alpha_face_inr hM hx, hαz]
  -- the successor of the new active edge
  have h1 : ¬ G.B.toCombinatorialMap.faceSucc (Sum.inr z0) =
      G.B.toCombinatorialMap.edgeInv (Sum.inr z0) := by
    rw [hαG]
    rw [hF] at ch1
    obtain ⟨w, hw, hφ⟩ := CycChain.apply_of_split (x := (Sum.inr z0 : GD M' (.face x y)))
      (A := P.map Sum.inl)
      (R := F.map Sum.inr ++ (M'.UR ++ M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
        M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv).map Sum.inl) ch1 (by simp)
      (by
        intro h0
        simp [hM.lr_ne] at h0)
    rw [hφ]
    intro hw1
    subst hw1
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨f, hf, hfe⟩ := List.mem_map.mp h
      have : f = z1 := Sum.inr_injective hfe
      have hm : f ∈ newF (glueN M' (.face x y)) := by rw [hF]; exact List.mem_cons_of_mem _ hf
      rw [mem_newF, this] at hm
      simp [hz1] at hm
    · simp at h
  have hlast : (C.map Sum.inl ++ (newB (glueN M' (.face x y))).map Sum.inr).getLast? =
      some (Sum.inr z1) := by
    rw [List.getLast?_append_of_ne_nil _ (by simpa using newB_ne_nil hn0)]
    simp [newB_getLast hn0, hz1]
  have hhead : (C.map Sum.inl ++ (newB (glueN M' (.face x y))).map Sum.inr).head? =
      some (Sum.inl c0) := by
    rw [hC']; simp
  have h2 : G.B.toCombinatorialMap.faceSucc (Sum.inr z1) = Sum.inl c0 :=
    ch2.2 _ hlast _ hhead
  have hc : peelCaseAt G (Sum.inr z0) = .face := by
    unfold peelCaseAt
    rw [if_neg h1, if_pos]
    rw [hαG, h2]
    exact hM.fwd c0 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (hCUL c0 (by rw [hC']; simp)))))
  have hCnd : C.Nodup := by
    have h := hM.outer_cycle.2.1
    rw [outerList_split M' j] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1
  have hcyc2 : IsCycleList G.B.toCombinatorialMap.faceSucc
      (C.map Sum.inl ++ (newB (glueN M' (.face x y))).map Sum.inr) := by
    refine isCycleList_iff.mpr ⟨?_, ?_, ch2⟩
    · simp [hC']
    · rw [List.nodup_append]
      refine ⟨hCnd.map Sum.inl_injective, (newB_nodup _).map Sum.inr_injective, ?_⟩
      simp
  have hpos : ∀ a ∈ C.map (Sum.inl : D → GD M' (.face x y)), decide (G.B.tail a) = true := by
    intro a ha
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ha
    exact decide_eq_true (hM.fwd c (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (hCUL c hc')))))
  have hneg : ∀ b ∈ ((newB (glueN M' (.face x y))).dropLast).map
      (Sum.inr : Fin (2 * glueN M' (.face x y)) → GD M' (.face x y)),
      ¬ decide (G.B.tail b) = true := by
    intro b hb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    have hfm := (mem_newB f).mp (List.mem_of_mem_dropLast hf)
    simp [hGdef, glue, glueB, glueTail, hfm]
  have hruns : faceRuns G (Sum.inr z0) =
      (C.map Sum.inl, ((newB (glueN M' (.face x y))).dropLast).map Sum.inr) := by
    simp only [faceRuns]
    rw [hαG, faceTail_eq_dropLast hcyc2 hlast,
      List.dropLast_append_of_ne_nil (by simpa using newB_ne_nil hn0), ← List.map_dropLast,
      List.takeWhile_append_of_pos hpos, List.dropWhile_append_of_pos hpos]
    obtain ⟨e1, e2⟩ := takeWhile_of_all_not hneg
    rw [e1, e2]; simp
  have hbl : (((newB (glueN M' (.face x y))).dropLast).map
      (Sum.inr : Fin (2 * glueN M' (.face x y)) → GD M' (.face x y))).length = y := by
    have h3 : glueN M' (.face x y) = y + 1 := rfl
    simp [newB_length, h3]
  have hCl' : (C.map (Sum.inl : D → GD M' (.face x y))).length = x + 1 := by simp [hCl]
  unfold planAt
  rw [hc]
  simp only [hruns, hbl, hCl']
  have hURG : G.UR = F.map Sum.inr ++ M'.UR.map Sum.inl := by
    show glueUR M' (.face x y) = _
    simp only [glueUR, hF]
    simp
  have hFm : (F.map (Sum.inr : Fin (2 * glueN M' (.face x y)) → GD M' (.face x y))).length = y := by
    simp [hFlen]
  have htake : List.take y G.UR = F.map Sum.inr := by
    rw [hURG]; exact List.take_left' hFm
  have hdrop : List.drop y G.UR = M'.UR.map Sum.inl := by
    rw [hURG]; exact List.drop_left' hFm
  have hrem : (Sum.inr z0 :: F.map Sum.inr : List (GD M' (.face x y))) =
      (newF (glueN M' (.face x y))).map Sum.inr := by
    rw [hF]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Step.face (x + 1 - 1) y = Step.face x y
    simp
  · intro w
    unfold Plan.rem
    show ¬ (w ∈ (Sum.inr z0 :: List.take y G.UR) ∨
      G.B.toCombinatorialMap.edgeInv w ∈ (Sum.inr z0 :: List.take y G.UR)) ↔ _
    rw [htake, hrem]
    rcases w with d | j
    · refine ⟨fun _ => ⟨d, rfl⟩, fun _ h => ?_⟩
      have hα : G.B.toCombinatorialMap.edgeInv (Sum.inl d) =
          Sum.inl (M'.B.toCombinatorialMap.edgeInv d) := rfl
      rcases h with h | h
      · simp at h
      · rw [hα] at h; simp at h
    · constructor
      · intro h
        exfalso
        apply h
        rcases Nat.even_or_odd' j.1 with ⟨k, hk | hk⟩
        · left
          exact List.mem_map.mpr ⟨j, (mem_newF j).mpr (by omega), rfl⟩
        · right
          rw [glue_alpha_face_inr hM hx]
          refine List.mem_map.mpr ⟨_, (mem_newF _).mpr ?_, rfl⟩
          simp [KState.alphaPerm_val, hk, KState.xor1_odd]
      · rintro ⟨d, hd⟩
        cases hd
  · show (G.UL.dropLast ++ C.map Sum.inl) = _
    rw [hUL]
    have : (P.map (Sum.inl : D → GD M' (.face x y)) ++ [Sum.inr z0]).dropLast =
        P.map Sum.inl := by simp
    rw [this, ← List.map_append, hP, hC, List.take_append_drop]
  · exact hdrop
  · show glueLR M' (.face x y) = _
    simp [glueLR]
  · rfl
  · intro d
    exact Iff.rfl

end face

end QMap

end BipolarBusemann

end
