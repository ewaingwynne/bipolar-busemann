module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR11
public import BipolarBusemann.Internal.KMSW.PeelQBase

/-!
# The surjectivity induction (packet K5c, part 12)

`AdmRun w`: every step of `w` is admissible for the marked map of the run so far.  `surj_Q1_of_face`: for every
`M` in `Q1` there is an admissible word `w` of length `present M - 1` whose run has marked map isomorphic to `M`,
*assuming the face case of the peeling step* (`FaceResult`); `peel_result_of_face` assembles the three cases.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

/-- Every step of the word is admissible for the marked map of the run so far. -/
inductive AdmRun : List Step → Prop
  | nil : AdmRun []
  | snoc {w : List Step} {t : Step} : AdmRun w →
      (KState.kmapQ (runSteps w) (KState.good_runSteps w)).Adm t → AdmRun (w ++ [t])

namespace QMap

/-- The statement of the face case of the peeling step (the analogue of `missingize_result`). -/
def FaceResult : Prop :=
  ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : QMap D), M.IsQ1 → ∀ {l : D},
    M.UL.getLast? = some l → peelCaseAt M l = .face → 2 ≤ M.present →
    ∀ (P : Plan D), P = planAt M l → ∀ hOK : P.OK M,
      (Plan.mkMap hOK).IsQ1 ∧ (Plan.mkMap hOK).present + 1 = M.present ∧
        ∃ hS : (Plan.mkMap hOK).IsStd,
          Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 P.step) M)

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

theorem IsQ.present_pos (h : M.IsQ) : 1 ≤ M.present := by
  classical
  obtain ⟨U, l, hU⟩ := exists_UL_last h
  have hfl : M.B.tail l := h.fwd l (by simp [hU])
  have hm := miss_active h (l := l) (by simp [hU])
  unfold present
  exact Finset.card_pos.mpr ⟨l, by simp [hfl, hm.1]⟩

/-- **The peeling step** on a `Q1`-map with at least two present edges: the plan is well formed, the peeled map
is in `Q1`, standard, one present edge smaller, the step is admissible and gluing it back gives `M`. -/
theorem peel_result_of_face (hf : FaceResult.{u}) (h : M.IsQ1) (h2 : 2 ≤ M.present) :
    ∃ hOK : (plan M).OK M, (Plan.mkMap hOK).IsQ1 ∧ (Plan.mkMap hOK).present + 1 = M.present ∧
      (Plan.mkMap hOK).Adm (plan M).step ∧
      ∃ hS : (Plan.mkMap hOK).IsStd, Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 (plan M).step) M) := by
  have hOK := plan_ok h h2
  obtain ⟨U, l, hU⟩ := exists_UL_last h.1
  have hl : M.UL.getLast? = some l := by rw [hU]; simp
  have hadm : (Plan.mkMap hOK).Adm (plan M).step := by
    have := peel_adm h h2
    rw [peel_of_ok hOK] at this
    exact this
  refine ⟨hOK, ?_⟩
  have hP : plan M = planAt M l := plan_eq_of_last hl
  have key : ∀ (P : Plan D), P = planAt M l → ∀ hOK : P.OK M,
      (Plan.mkMap hOK).IsQ1 ∧ (Plan.mkMap hOK).present + 1 = M.present ∧
        ∃ hS : (Plan.mkMap hOK).IsStd,
          Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 P.step) M) := by
    intro P hP' hOK'
    cases hc : peelCaseAt M l with
    | pendant => exact pendant_result h hl hc h2 P hP' hOK'
    | missingize => exact missingize_result h hl hc P hP' hOK'
    | face => exact hf D M h hl hc h2 P hP' hOK'
  obtain ⟨h1, h3, h4⟩ := key (plan M) hP hOK
  exact ⟨h1, h3, hadm, h4⟩

theorem nonempty_qiso_of_state_eq {s s' : KState} (hs : s = s') (hg : KState.Good s) (hg' : KState.Good s')
    {E : Type u} [Fintype E] [DecidableEq E] {N : QMap E}
    (I : Nonempty (QIso (KState.kmapQ s hg) N)) : Nonempty (QIso (KState.kmapQ s' hg') N) := by
  subst hs; exact I

end QMap

/-- **`surj_Q1`, conditional on the face case.**  Every `Q1`-map is isomorphic to the marked map of the run of
an admissible word `w` of length `present M - 1`. -/
theorem surj_Q1_of_face (hf : QMap.FaceResult.{u}) {D : Type u} [Fintype D] [DecidableEq D]
    (M : QMap D) (h : M.IsQ1) :
    ∃ w : List Step, AdmRun w ∧
      Nonempty (QMap.QIso (KState.kmapQ (runSteps w) (KState.good_runSteps w)) M) ∧
      w.length + 1 = M.present := by
  suffices H : ∀ n, ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : QMap D), M.IsQ1 →
      M.present = n → ∃ w : List Step, AdmRun w ∧
        Nonempty (QMap.QIso (KState.kmapQ (runSteps w) (KState.good_runSteps w)) M) ∧
        w.length + 1 = M.present from H _ D M h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D _ _ M h hn
    by_cases h1 : M.present = 1
    · exact ⟨[], AdmRun.nil, KState.base_case h h1, by simp [h1]⟩
    · have h2 : 2 ≤ M.present := by have := h.1.present_pos; omega
      obtain ⟨hOK, hQ, hpres, hadm, hS, ⟨I2⟩⟩ := QMap.peel_result_of_face hf h h2
      obtain ⟨w', hw', ⟨I1⟩, hlen⟩ := ih (QMap.Plan.mkMap hOK).present (by omega) _
        (QMap.Plan.mkMap hOK) hQ rfl
      have hadm' : (KState.kmapQ (runSteps w') (KState.good_runSteps w')).Adm (QMap.plan M).step :=
        (QMap.Adm_iff I1 _).mp hadm
      refine ⟨w' ++ [(QMap.plan M).step], AdmRun.snoc hw' hadm', ?_, ?_⟩
      · obtain ⟨J⟩ := KState.kmapQ_step (KState.good_runSteps w') (QMap.plan M).step hadm'
        have K := QMap.glueQIso I1 (KState.kmapQ_noMissing _) hS.1 (QMap.plan M).step
        exact QMap.nonempty_qiso_of_state_eq (runSteps_append_singleton w' _).symm _ _
          ⟨(J.trans K).trans I2⟩
      · simp only [List.length_append, List.length_singleton]; omega

end BipolarBusemann

end
