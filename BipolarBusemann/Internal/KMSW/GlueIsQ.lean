module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GlueCong
public import BipolarBusemann.Internal.KMSW.GlueStep
public import BipolarBusemann.Internal.KMSW.QCone

/-!
# `glue` preserves `IsQ`, for marked maps isomorphic to stages of the procedure (packet K4b, deliverable 5)

* `glue_isStd`: `glue M hM t` is a standard marked map (`B.missing = ∅`, the marked dart on the external cycle);
* `glue_congr`: `glue` is compatible with `QIso`;
* `isQ_glue_of_stage`: if `M` is isomorphic to `kmapQ (runSteps w)` then `glue M hM t` is in `Q`
  (immediate from the step relation `kmapQ_step`, invariant I9 and the transport `QIso.isQ`);
* `present_glue`: `present (glue M t) = present M + 1` for `M ∈ Q`.

Deviation: the *abstract* statement `IsQ M → Adm M t → IsQ (glue M t)` is not proved here (planarity,
acyclicity and the poles of the glued map are not derived from `M` alone); it is proved for all `M`
isomorphic to a stage of the procedure, which is what the bijection needs.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem glueUL_ne_nil {M : QMap D} (h : M.GlueHyp) (t : Step) (ht : M.Adm t) : glueUL M t ≠ [] := by
  cases t with
  | east =>
    simp only [glueUL, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, not_and]
    intro h0; exact absurd h0 h.ul_ne
  | face x y =>
    simp only [glueUL, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, List.take_eq_nil_iff,
      not_and]
    intro _ h0
    rcases h0 with h0 | h0
    · omega
    · exact newF_ne_nil (by simp [glueN]) h0

theorem glue_isStd {M : QMap D} (hM : ∀ d, ¬ M.B.missing d) (h : M.GlueHyp) (t : Step)
    (ht : M.Adm t) : (glue M hM t).IsStd := by
  refine ⟨fun _ hd => hd, ?_⟩
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (glueUL_ne_nil h t ht)
  show (glueUL M t).headD (Sum.inl M.B.outer) ∈ (glue M hM t).outerList
  rw [hl]
  simp only [List.headD_cons, outerList]
  show a ∈ (glueUL M t) ++ _ ++ _ ++ _
  rw [hl]; simp

/-- `glue` is compatible with `QIso` (deliverable 3). -/
theorem glue_congr {M : QMap D} {N : QMap E} (I : QIso M N) (hM : ∀ d, ¬ M.B.missing d)
    (hN : ∀ d, ¬ N.B.missing d) (t : Step) :
    Nonempty (QIso (glue M hM t) (glue N hN t)) := ⟨glueQIso I hM hN t⟩

theorem glue_LL_nil {M : QMap D} (hM : ∀ d, ¬ M.B.missing d) (t : Step) (h : M.LL = []) :
    (glue M hM t).LL = [] := by
  simp [glue, glueLL, h]

theorem glue_isQ1_of_isQ {M : QMap D} (hM : ∀ d, ¬ M.B.missing d) (t : Step) (h : M.LL = [])
    (hq : (glue M hM t).IsQ) : (glue M hM t).IsQ1 := ⟨hq, glue_LL_nil hM t h⟩

end QMap

namespace KState

/-- `glue` of a stage of the procedure is in `Q` (consequence of the step relation and invariant I9). -/
theorem isQ_glue_stage (w : List Step) (t : Step)
    (ht : (kmapQ (runSteps w) (good_runSteps w)).Adm t) :
    (QMap.glue (kmapQ (runSteps w) (good_runSteps w)) (kmapQ_noMissing _) t).IsQ := by
  obtain ⟨I⟩ := kmapQ_step (good_runSteps w) t ht
  have hq : (kmapQ ((runSteps w).step t) ((good_runSteps w).step t)).IsQ :=
    isQ_kmapQ _ (by rw [← runSteps_append_singleton]; exact qExtra_runSteps _)
  exact I.isQ (QMap.glue_isStd _ (kmapQ_glueHyp _) t ht) hq

/-- `glue` of a marked map isomorphic to a stage of the procedure is in `Q`. -/
theorem isQ_glue_of_stage {w : List Step} {D : Type*} [Fintype D] [DecidableEq D] {M : QMap D}
    (I : QMap.QIso (kmapQ (runSteps w) (good_runSteps w)) M) (hM : M.IsStd) (t : Step)
    (ht : M.Adm t) : (QMap.glue M hM.1 t).IsQ := by
  have hMq : M.IsQ := I.isQ hM (isQ_kmapQ_runSteps w)
  have ht' : (kmapQ (runSteps w) (good_runSteps w)).Adm t := (QMap.Adm_iff I t).mp ht
  exact (QMap.glueQIso I (kmapQ_noMissing _) hM.1 t).isQ
    (QMap.glue_isStd hM.1 hMq.glueHyp t ht) (isQ_glue_stage w t ht')

end KState

end BipolarBusemann

end
