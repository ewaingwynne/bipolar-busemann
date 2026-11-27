module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelGlueAux

/-!
# Assembling `peel_glue` from the plan of the glued map (packet K5a)

If the plan of `G = glue M' t` has step `t`, deletes exactly the new darts, and its lists are the lists of `M'`
(with `inl`), then `peel G` has step `t` and previous map isomorphic to `M'`.  The case analysis (which plan the
glued map has) is in `PeelGlueEast` and `PeelGlueFace`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D]

/-- The plan of a glued map has the shape needed to recover the old map. -/
structure GlueShape (M' : QMap D) (hM : M'.IsQ) (t : Step) (P : Plan (GD M' t)) : Prop where
  step : P.step = t
  rem : ∀ x, ¬ P.rem (glue M' hM.noMissing t) x ↔ ∃ d, x = Sum.inl d
  UL : P.UL' = M'.UL.map Sum.inl
  UR : P.UR' = M'.UR.map Sum.inl
  LR : P.LR' = M'.LR.map Sum.inl
  LL : P.LL' = M'.LL.map Sum.inl
  miss : ∀ d, P.miss' (Sum.inl d) ↔ M'.miss d

theorem formPerm_inl_of_cycle {X Y : Type*} [DecidableEq X] [DecidableEq Y] {φ : Equiv.Perm X}
    {l : List X} (h : IsCycleList φ l) {d : X} (hd : d ∈ l) :
    (l.map (Sum.inl : X → X ⊕ Y)).formPerm (Sum.inl d) = Sum.inl (φ d) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hnd : (l.map (Sum.inl : X → X ⊕ Y)).Nodup := h.2.1.map Sum.inl_injective
  have := List.formPerm_apply_getElem (l.map (Sum.inl : X → X ⊕ Y)) hnd i (by simpa using hi)
  simp only [List.getElem_map] at this
  rw [this, h.2.2 i hi]
  simp

theorem glueAlpha_inl (M : QMap D) (t : Step) (d : D) :
    glueAlpha M t (Sum.inl d) = Sum.inl (M.B.toCombinatorialMap.edgeInv d) := rfl

theorem newOuter_glue {M' : QMap D} (hM : M'.IsQ) {t : Step} {P : Plan (GD M' t)} (hP : GlueShape M' hM t P) :
    P.newOuter (glue M' hM.noMissing t) = M'.outerList.map Sum.inl := by
  have hα : ∀ l : List D, (l.map (Sum.inl : D → GD M' t)).reverse.map
      (glue M' hM.noMissing t).B.toCombinatorialMap.edgeInv =
      (l.reverse.map M'.B.toCombinatorialMap.edgeInv).map Sum.inl := by
    intro l
    simp only [List.map_reverse, List.map_map]
    congr 1
  unfold Plan.newOuter outerList
  rw [hP.UL, hP.UR, hP.LR, hP.LL, hα, hα]
  simp [List.map_append]

theorem psi_glue {M' : QMap D} (hM : M'.IsQ) {t : Step} (ht : M'.Adm t) {P : Plan (GD M' t)}
    (hP : GlueShape M' hM t P) (d : D) :
    P.psi (glue M' hM.noMissing t) (Sum.inl d) =
      Sum.inl (M'.B.toCombinatorialMap.faceSucc d) := by
  unfold Plan.psi
  rw [newOuter_glue hM hP]
  by_cases hd : d ∈ M'.outerList
  · rw [if_pos (List.mem_map_of_injective Sum.inl_injective |>.mpr hd)]
    exact formPerm_inl_of_cycle hM.outer_cycle hd
  · rw [if_neg (by rwa [List.mem_map_of_injective Sum.inl_injective])]
    exact (DFunLike.congr_fun (glueCM_faceSucc M' t) (Sum.inl d)).trans
      (gluePhi_inl_of_notMem hM.glueHyp ht hd)

theorem ok_glue {M' : QMap D} (hM : M'.IsQ) {t : Step} (ht : M'.Adm t) {P : Plan (GD M' t)}
    (hP : GlueShape M' hM t P) : P.OK (glue M' hM.noMissing t) := by
  refine ⟨fun d hd => hd, ?_, ?_, ?_⟩
  · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hM.ul_ne
    exact ⟨Sum.inl a, (hP.rem _).mpr ⟨a, rfl⟩⟩
  · intro x hx
    obtain ⟨d, rfl⟩ := (hP.rem x).mp hx
    rw [psi_glue hM ht hP]
    exact (hP.rem _).mpr ⟨_, rfl⟩
  · intro a ha b hb hab
    obtain ⟨d, rfl⟩ := (hP.rem a).mp ha
    obtain ⟨e, rfl⟩ := (hP.rem b).mp hb
    rw [psi_glue hM ht hP, psi_glue hM ht hP] at hab
    rw [M'.B.toCombinatorialMap.faceSucc.injective (Sum.inl_injective hab)]

/-- The dart `d` of `M'` as a surviving dart of the glued map. -/
def keptInl {M' : QMap D} {hM : M'.IsQ} {t : Step} {P : Plan (GD M' t)} (hP : GlueShape M' hM t P) (d : D) :
    P.Kept (glue M' hM.noMissing t) :=
  ⟨Sum.inl d, (hP.rem _).mpr ⟨d, rfl⟩⟩

theorem keptInl_bijective {M' : QMap D} {hM : M'.IsQ} {t : Step} {P : Plan (GD M' t)} (hP : GlueShape M' hM t P) :
    Function.Bijective (keptInl hP) := by
  refine ⟨fun a b h => Sum.inl_injective (congrArg Subtype.val h), fun k => ?_⟩
  obtain ⟨d, hd⟩ := (hP.rem k.1).mp k.2
  exact ⟨d, Subtype.ext hd.symm⟩

theorem liftKept_inl {M' : QMap D} {hM : M'.IsQ} {t : Step} {P : Plan (GD M' t)} (hP : GlueShape M' hM t P)
    (l : List D) :
    Plan.liftKept (glue M' hM.noMissing t) P (l.map Sum.inl) = l.map (keptInl hP) := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  rw [Plan.map_val_liftKept_of, List.map_map]
  · rfl
  · intro x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    exact (hP.rem _).mpr ⟨d, rfl⟩

/-- **Assembly**: with the glued plan of the right shape, `peel (glue M' t)` undoes the step `t`. -/
theorem peel_glue_of_shape {M' : QMap D} (hM : M'.IsQ) {t : Step} (ht : M'.Adm t)
    (hP : GlueShape M' hM t (plan (glue M' hM.noMissing t))) :
    (peel (glue M' hM.noMissing t)).step = t ∧
      Nonempty (QIso (peel (glue M' hM.noMissing t)).map M') := by
  have hOK := ok_glue hM ht hP
  rw [peel_of_ok hOK]
  refine ⟨hP.step, ⟨QIso.symm ?_⟩⟩
  refine
    { e := Equiv.ofBijective (keptInl hP) (keptInl_bijective hP)
      edgeInv_comm := fun d => rfl
      phi_comm := fun d => ?_
      tail_iff := fun d => Iff.rfl
      miss_iff := fun d => (hP.miss d)
      UL_eq := ?_
      UR_eq := ?_
      LR_eq := ?_
      LL_eq := ?_ }
  · refine Subtype.ext ?_
    have h1 := congrArg (fun f => ((f (keptInl hP d) : Plan.Kept _ _) : GD M' t))
      (Plan.keptCM_faceSucc hOK)
    refine Eq.trans ?_ h1.symm
    exact (psi_glue hM ht hP d).symm
  · show Plan.liftKept _ _ _ = _
    rw [hP.UL]; exact liftKept_inl hP _
  · show Plan.liftKept _ _ _ = _
    rw [hP.UR]; exact liftKept_inl hP _
  · show Plan.liftKept _ _ _ = _
    rw [hP.LR]; exact liftKept_inl hP _
  · show Plan.liftKept _ _ _ = _
    rw [hP.LL]; exact liftKept_inl hP _

end QMap

end BipolarBusemann

end
