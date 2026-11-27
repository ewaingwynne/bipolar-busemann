module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR22
public import BipolarBusemann.Internal.KMSW.PeelR12

/-!
# The face case result, `peel_result` and `surj_Q1` (packet K5c, part 23)

* `face_result` : the analogue of `missingize_result` / `pendant_result` for the face case;
* `peel_result` : the peeling step on a `Q1`-map with at least two present edges;
* `surj_Q1` : **surjectivity** of the KMSW procedure on `Q1`: every `Q1`-map is isomorphic to the marked map of
  the run of an admissible word of length `present - 1`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

theorem face_result : FaceResult.{u} := by
  intro D _ _ M h l hUL hc h2 P hP hOK
  obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp hUL
  obtain ⟨hnp, hφ⟩ := (peelCaseAt_eq_face_iff M l).mp hc
  obtain ⟨fwd, bwd, hr, hne, hf, hb, hC, hlen, hrev⟩ := h.1.face_data h.2 hU hnp hφ
  have hh : FaceHyp M l U fwd bwd := ⟨h.1, h.2, hU, hc, hr, hne, hf, hb, hC, hlen, hrev⟩
  subst hP
  have key : ∀ (P : Plan D), P = facePlan M l U fwd bwd.length → ∀ hOK : P.OK M,
      (Plan.mkMap hOK).IsQ1 ∧ (Plan.mkMap hOK).present + 1 = M.present ∧
      ∃ hS : (Plan.mkMap hOK).IsStd,
        Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 P.step) M) := by
    intro P hP hOK
    subst hP
    have hQ' := hh.mkMap_isQ hOK
    obtain ⟨hS, ⟨I⟩⟩ := hh.glue_peel hOK
    refine ⟨⟨hQ', hh.mkMap_LL hOK⟩, ?_, hS, ⟨I⟩⟩
    have hx : (Plan.mkMap hOK).Adm (.face (fwd.length - 1) bwd.length) := by
      show fwd.length - 1 + 1 ≤ (Plan.mkMap hOK).UL.length
      rw [hh.adm_mkMap hOK]
      have : 0 < fwd.length := List.length_pos_iff.mpr hh.fwd_ne
      omega
    have h1 := present_glue hS.1 hQ' (.face (fwd.length - 1) bwd.length) hx
    exact h1.symm.trans I.present_eq.symm
  exact key _ hh.plan_eq hOK

/-- **The peeling step** on a `Q1`-map with at least two present edges (unconditional). -/
theorem peel_result {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} (h : M.IsQ1)
    (h2 : 2 ≤ M.present) :
    ∃ hOK : (plan M).OK M, (Plan.mkMap hOK).IsQ1 ∧ (Plan.mkMap hOK).present + 1 = M.present ∧
      (Plan.mkMap hOK).Adm (plan M).step ∧
      ∃ hS : (Plan.mkMap hOK).IsStd,
        Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 (plan M).step) M) :=
  peel_result_of_face face_result h h2

end QMap

/-- **Surjectivity** (K5c): every marked map of the class `Q1` is isomorphic to the marked map of the run of an
admissible word `w`, of length `present M - 1`. -/
theorem surj_Q1 {D : Type u} [Fintype D] [DecidableEq D] (M : QMap D) (h : M.IsQ1) :
    ∃ w : List Step, AdmRun w ∧
      Nonempty (QMap.QIso (KState.kmapQ (runSteps w) (KState.good_runSteps w)) M) ∧
      w.length + 1 = M.present :=
  surj_Q1_of_face QMap.face_result M h

end BipolarBusemann

end
