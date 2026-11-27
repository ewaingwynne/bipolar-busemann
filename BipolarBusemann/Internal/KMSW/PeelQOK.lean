module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQPend
public import BipolarBusemann.Internal.KMSW.PeelQFace
public import BipolarBusemann.Internal.KMSW.PeelQMiss

/-!
# `plan_ok` (packet K5b, deliverable 1)

For `M` in `Q1` with `2 ≤ present M`, the plan of `peel` is well formed, so `peel M` is `Plan.mkMap`.
-/

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

/-- **Deliverable 1**: `Plan.OK (plan M) M` for `M ∈ Q1` with at least two present edges. -/
theorem plan_ok (h : M.IsQ1) (h2 : 2 ≤ M.present) : (plan M).OK M := by
  obtain ⟨U, l, hU⟩ := exists_UL_last h.1
  have hl : M.UL.getLast? = some l := by rw [hU]; simp
  rw [plan_eq_of_last hl]
  cases hc : peelCaseAt M l with
  | pendant => exact ok_pendant h.1 h.2 hl hc h2
  | missingize => exact ok_missingize h.1 hl hc
  | face => exact ok_face h.1 h.2 hl hc

theorem Plan.adm_mkMap {P : Plan D} (hOK : P.OK M)
    (hstep : ∀ x y, P.step = .face x y → x + 1 ≤ P.UL'.length ∧ ∀ d ∈ P.UL', ¬ P.rem M d) :
    (Plan.mkMap hOK).Adm P.step := by
  cases hs : P.step with
  | east => trivial
  | face x y =>
    obtain ⟨h1, h2⟩ := hstep x y hs
    show x + 1 ≤ (Plan.liftKept M P P.UL').length
    have := congrArg List.length (Plan.map_val_liftKept_of (M := M) (P := P) h2)
    simp only [List.length_map] at this
    omega

/-- **Deliverable 3**: the peeled step is admissible for the peeled map. -/
theorem peel_adm (h : M.IsQ1) (h2 : 2 ≤ M.present) : (peel M).map.Adm (peel M).step := by
  have hOK := plan_ok h h2
  rw [peel_of_ok hOK]
  apply Plan.adm_mkMap hOK
  intro x y hxy
  obtain ⟨U, l, hU⟩ := exists_UL_last h.1
  have hl : M.UL.getLast? = some l := by rw [hU]; simp
  rw [plan_eq_of_last hl] at hxy ⊢
  cases hc : peelCaseAt M l with
  | pendant => rw [planAt_pendant hc] at hxy; simp at hxy
  | missingize => rw [planAt_missingize hc] at hxy; simp at hxy
  | face =>
    have hp := planAt_face (M := M) hc
    obtain ⟨hnp, hφ⟩ := (peelCaseAt_eq_face_iff M l).mp hc
    obtain ⟨fwd, bwd, hr, hne, hf, hb, hC, hlen, hrev⟩ := h.1.face_data h.2 hU hnp hφ
    have hk := face_not_rem h.1 h.2 hl hc
    refine ⟨?_, fun d hd => hk d (by simp [Plan.newOuter, hd])⟩
    rw [hp, hr] at hxy ⊢
    simp only [Step.face.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    have : 0 < fwd.length := List.length_pos_iff.mpr hne
    simp [hU]; omega

end QMap

end BipolarBusemann

end
