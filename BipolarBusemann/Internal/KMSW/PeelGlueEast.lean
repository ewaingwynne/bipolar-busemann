module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelGlueAssemble

/-!
# The plan of `glue M' east` (packet K5a): pendant case

For `UR = []` the glued map `glue M' east` has a pendant top edge: `peel` is in case (a) and its plan has the
shape required by `peel_glue_of_shape`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D]

theorem newF_eq_of_one {n : ℕ} (h : n = 1) : newF n = [⟨0, by omega⟩] := by
  subst h; exact newF_one_list

theorem newB_eq_of_one {n : ℕ} (h : n = 1) : newB n = [⟨1, by omega⟩] := by
  subst h; exact newB_one_list

theorem plan_eq_of_last {M : QMap D} {l : D} (h : M.UL.getLast? = some l) : plan M = planAt M l := by
  unfold plan; rw [h]

theorem glue_UL_east_b {M' : QMap D} (hM : M'.IsQ) (hU : M'.UR = []) :
    (glue M' hM.noMissing .east).UL =
      M'.UL.map Sum.inl ++ [Sum.inr ⟨0, by have := glueN_east_b hU; omega⟩] := by
  have hn := glueN_east_b hU
  show glueUL M' .east = _
  simp only [glueUL, hU, newF_eq_of_one hn]
  simp

theorem glue_LR_east_b {M' : QMap D} (hM : M'.IsQ) (hU : M'.UR = []) :
    (glue M' hM.noMissing .east).LR =
      M'.LR.map Sum.inl ++ [Sum.inr ⟨0, by have := glueN_east_b hU; omega⟩] := by
  have hn := glueN_east_b hU
  show glueLR M' .east = _
  simp only [glueLR, newF_eq_of_one hn]
  simp

theorem glue_phi_east_b {M' : QMap D} (hM : M'.IsQ) (hU : M'.UR = []) :
    (glue M' hM.noMissing .east).B.toCombinatorialMap.faceSucc
        (Sum.inr ⟨0, by have := glueN_east_b hU; omega⟩) =
      Sum.inr ⟨1, by have := glueN_east_b hU; omega⟩ := by
  have hn := glueN_east_b hU
  have hch := glue_east_b_cycChain hM.glueHyp hU
  rw [newF_eq_of_one hn, newB_eq_of_one hn] at hch
  have := hch.apply_of_cons (A := M'.UL.map Sum.inl) (x := Sum.inr ⟨0, by omega⟩)
    (z := Sum.inr ⟨1, by omega⟩)
    (B := (M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
      M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv).map Sum.inl) (by simp)
  exact (DFunLike.congr_fun (glueCM_faceSucc M' .east) _).trans this

theorem glue_alpha_east_b {M' : QMap D} (hM : M'.IsQ) (hU : M'.UR = []) :
    (glue M' hM.noMissing .east).B.toCombinatorialMap.edgeInv
        (Sum.inr ⟨0, by have := glueN_east_b hU; omega⟩) =
      Sum.inr ⟨1, by have := glueN_east_b hU; omega⟩ := by
  show glueAlpha M' .east _ = _
  simp only [glueAlpha, Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]
  apply Fin.ext
  simp [KState.alphaPerm_val, KState.xor1_even 0]

theorem plan_glue_east_b {M' : QMap D} (hM : M'.IsQ) (hU : M'.UR = []) :
    GlueShape M' hM .east (plan (glue M' hM.noMissing .east)) := by
  have hn := glueN_east_b hU
  have hUL := glue_UL_east_b hM hU
  have hl : (glue M' hM.noMissing .east).UL.getLast? =
      some (Sum.inr ⟨0, by omega⟩) := by rw [hUL]; simp
  rw [plan_eq_of_last hl]
  have hc : peelCaseAt (glue M' hM.noMissing .east) (Sum.inr ⟨0, by omega⟩) = .pendant := by
    unfold peelCaseAt
    rw [if_pos]
    rw [glue_phi_east_b hM hU, glue_alpha_east_b hM hU]
  unfold planAt
  rw [hc]
  simp only
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold Plan.rem
    rcases x with d | j
    · refine ⟨fun _ => ⟨d, rfl⟩, fun _ h => ?_⟩
      have hα : (glue M' hM.noMissing .east).B.toCombinatorialMap.edgeInv (Sum.inl d) =
          Sum.inl (M'.B.toCombinatorialMap.edgeInv d) := rfl
      rcases h with h | h
      · simp at h
      · rw [hα] at h; simp at h
    · constructor
      · intro h
        exfalso
        apply h
        have hj : j.1 < 2 := by have := j.2; omega
        by_cases h0 : j.1 = 0
        · left
          exact List.mem_singleton.mpr (congrArg Sum.inr (Fin.ext h0))
        · right
          have h1 : j.1 = 1 := by omega
          refine List.mem_singleton.mpr ?_
          show glueAlpha M' .east (Sum.inr j) = _
          simp only [glueAlpha, Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]
          apply Fin.ext
          simp [KState.alphaPerm_val, h1]
      · rintro ⟨d, hd⟩
        cases hd
  · rw [hUL]; simp
  · simp [glue, glueUR, hU]
  · rw [glue_LR_east_b hM hU]; simp
  · simp [glue, glueLL]
  · intro d
    simp [glue, glueMiss, hU]

/-! ### The case `UR = u :: R` (no new edge: `u` becomes present) -/

theorem newF_eq_nil_of_zero {n : ℕ} (h : n = 0) : newF n = [] := by
  subst h; rfl

theorem east_a_not_pendant {M' : QMap D} (hM : M'.IsQ) {u : D} {R : List D} (hUR : M'.UR = u :: R) :
    M'.B.toCombinatorialMap.faceSucc u ≠ M'.B.toCombinatorialMap.edgeInv u := by
  have hch := (isCycleList_iff.mp hM.outer_cycle).2.2
  have hu : M'.B.tail u := hM.fwd u (by simp [hUR])
  have hnt : ¬ M'.B.tail (M'.B.toCombinatorialMap.edgeInv u) :=
    (FaceShape.tail_edgeInv hM.noMissing u).not.mpr (not_not.mpr hu)
  cases R with
  | cons v R' =>
    have h1 : M'.outerList = M'.UL ++ u :: v :: (R' ++ M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
        M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv) := by
      simp [outerList, hUR]
    have := CycChain.apply_of_cons hch h1
    rw [this]
    intro h
    exact hnt (h ▸ hM.fwd v (by simp [hUR]))
  | nil =>
    obtain ⟨L0, q, hq⟩ : ∃ L0 q, M'.LR = L0 ++ [q] := by
      rcases List.eq_nil_or_concat M'.LR with h | ⟨L0, q, h⟩
      · exact absurd h hM.lr_ne
      · exact ⟨L0, q, by simpa using h⟩
    have h1 : M'.outerList = M'.UL ++ u :: M'.B.toCombinatorialMap.edgeInv q ::
        (L0.reverse.map M'.B.toCombinatorialMap.edgeInv ++
        M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv) := by
      simp [outerList, hUR, hq]
    have := CycChain.apply_of_cons hch h1
    rw [this]
    intro h
    have hqu : q = u := M'.B.toCombinatorialMap.edgeInv.injective h
    have := hM.disj.2 u (by simp [hUR])
    exact this.2 (by rw [← hqu, hq]; simp)

theorem east_a_not_face {M' : QMap D} (hM : M'.IsQ) {u : D} {R : List D} (hUR : M'.UR = u :: R) :
    ¬ M'.B.tail (M'.B.toCombinatorialMap.faceSucc (M'.B.toCombinatorialMap.edgeInv u)) := by
  have hch := (isCycleList_iff.mp hM.outer_cycle).2.2
  have hu : M'.B.tail u := hM.fwd u (by simp [hUR])
  have hnt : ¬ M'.B.tail (M'.B.toCombinatorialMap.edgeInv u) :=
    (FaceShape.tail_edgeInv hM.noMissing u).not.mpr (not_not.mpr hu)
  intro ht
  have hv : dartTailVertex M'.B (M'.B.toCombinatorialMap.faceSucc (M'.B.toCombinatorialMap.edgeInv u)) =
      dartTailVertex M'.B u := by
    rw [FaceShape.vtx_phi, FaceShape.head_edgeInv]
  have hpu := hM.p3_ur u (by simp [hUR]) _ ht hv
  obtain ⟨U', a, hUa⟩ : ∃ U' a, M'.UL = U' ++ [a] := by
    rcases List.eq_nil_or_concat M'.UL with h | ⟨U', a, h⟩
    · exact absurd h hM.ul_ne
    · exact ⟨U', a, by simpa using h⟩
  have h1 : M'.outerList = U' ++ a :: u :: (R ++ M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
      M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv) := by
    simp [outerList, hUR, hUa]
  have hau := CycChain.apply_of_cons hch h1
  have : M'.B.toCombinatorialMap.edgeInv u = a :=
    M'.B.toCombinatorialMap.faceSucc.injective (hpu.trans hau.symm)
  exact hnt (this ▸ hM.fwd a (by simp [hUa]))

theorem glue_UL_east_a {M' : QMap D} (hM : M'.IsQ) {u : D} {R : List D} (hUR : M'.UR = u :: R) :
    (glue M' hM.noMissing .east).UL = M'.UL.map Sum.inl ++ [Sum.inl u] := by
  have hn := glueN_east_a (M := M') (by simp [hUR])
  show glueUL M' .east = _
  simp only [glueUL, hUR, newF_eq_nil_of_zero (n := glueN M' .east) hn]
  simp

theorem glue_LR_east_a {M' : QMap D} (hM : M'.IsQ) {u : D} {R : List D} (hUR : M'.UR = u :: R) :
    (glue M' hM.noMissing .east).LR = M'.LR.map Sum.inl := by
  have hn := glueN_east_a (M := M') (by simp [hUR])
  show glueLR M' .east = _
  simp only [glueLR, newF_eq_nil_of_zero (n := glueN M' .east) hn]
  simp

theorem plan_glue_east_a {M' : QMap D} (hM : M'.IsQ) {u : D} {R : List D} (hUR : M'.UR = u :: R) :
    GlueShape M' hM .east (plan (glue M' hM.noMissing .east)) := by
  have hn := glueN_east_a (M := M') (by simp [hUR])
  have hUL := glue_UL_east_a hM hUR
  have hl : (glue M' hM.noMissing .east).UL.getLast? = some (Sum.inl u) := by rw [hUL]; simp
  rw [plan_eq_of_last hl]
  have hφ : ∀ d, (glue M' hM.noMissing .east).B.toCombinatorialMap.faceSucc (Sum.inl d) =
      Sum.inl (M'.B.toCombinatorialMap.faceSucc d) := by
    intro d
    refine (DFunLike.congr_fun (glueCM_faceSucc M' .east) _).trans ?_
    show glueRho M' .east (Sum.inl (M'.B.toCombinatorialMap.faceSucc d)) = _
    rw [glueRho_east_a (by simp [hUR])]; rfl
  have hα : (glue M' hM.noMissing .east).B.toCombinatorialMap.edgeInv (Sum.inl u) =
      Sum.inl (M'.B.toCombinatorialMap.edgeInv u) := rfl
  have h1 : ¬ (glue M' hM.noMissing .east).B.toCombinatorialMap.faceSucc (Sum.inl u) =
      (glue M' hM.noMissing .east).B.toCombinatorialMap.edgeInv (Sum.inl u) := by
    rw [hα, hφ]
    intro h
    exact east_a_not_pendant hM hUR (Sum.inl_injective h)
  have h2 : ¬ (glue M' hM.noMissing .east).B.tail
      ((glue M' hM.noMissing .east).B.toCombinatorialMap.faceSucc
        ((glue M' hM.noMissing .east).B.toCombinatorialMap.edgeInv (Sum.inl u))) := by
    rw [hα, hφ]
    exact east_a_not_face hM hUR
  have hc : peelCaseAt (glue M' hM.noMissing .east) (Sum.inl u) = .missingize := by
    unfold peelCaseAt
    rw [if_neg h1, if_neg h2]
  unfold planAt
  rw [hc]
  simp only
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold Plan.rem
    simp only [List.not_mem_nil, false_or, not_false_eq_true, true_iff]
    rcases x with d | j
    · exact ⟨d, rfl⟩
    · exact absurd j.2 (by omega)
  · rw [hUL]; simp
  · simp [glue, glueUR, hUR]
  · rw [glue_LR_east_a hM hUR]
  · simp [glue, glueLL]
  · intro d
    have hmu : M'.miss u := (hM.miss_iff u).mpr (Or.inl (by simp [hUR]))
    have hmα : M'.miss (M'.B.toCombinatorialMap.edgeInv u) :=
      (hM.miss_iff _).mpr (Or.inr (Or.inr (Or.inl (by
        rw [M'.B.toCombinatorialMap.edgeInv_invol]; simp [hUR]))))
    show ((glue M' hM.noMissing .east).miss (Sum.inl d) ∨ Sum.inl d = Sum.inl u ∨
      Sum.inl d = (glue M' hM.noMissing .east).B.toCombinatorialMap.edgeInv (Sum.inl u)) ↔ _
    rw [hα]
    constructor
    · rintro (⟨h, -⟩ | h | h)
      · exact h
      · rw [Sum.inl_injective h]; exact hmu
      · rw [Sum.inl_injective h]; exact hmα
    · intro h
      by_cases hd : d = u ∨ d = M'.B.toCombinatorialMap.edgeInv u
      · rcases hd with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨h, by simpa [hUR, eq_comm] using hd⟩

end QMap

end BipolarBusemann

end
