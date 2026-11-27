module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR10

/-!
# The pendant case: the result (packet K5c, part 11)

`pendant_result` is the analogue of `missingize_result` for the pendant case: the peeled map is in `Q1`,
standard, has one present edge fewer, and gluing back the peeled step gives a map isomorphic to `M`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

theorem pendant_result (h : M.IsQ1) {l : D} (hUL : M.UL.getLast? = some l)
    (hc : peelCaseAt M l = .pendant) (h2 : 2 ≤ M.present) (P : Plan D) (hP : P = planAt M l)
    (hOK : P.OK M) :
    (Plan.mkMap hOK).IsQ1 ∧ (Plan.mkMap hOK).present + 1 = M.present ∧
      ∃ hS : (Plan.mkMap hOK).IsStd,
        Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 P.step) M) := by
  obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp hUL
  obtain ⟨U'', a, L'', b, hUL2, hUR, hLR⟩ :=
    h.1.pendant_shape h.2 hU ((peelCaseAt_eq_pendant_iff M l).mp hc) h2
  have hphi := (peelCaseAt_eq_pendant_iff M l).mp hc
  have hh : PendHyp M l a b U'' L'' := ⟨h.1, h.2, hUL2, hUR, hLR, hphi⟩
  have hpl : planAt M l = pendPlan M l a b U'' L'' := by
    rw [planAt_pendant hc]
    simp [pendPlan, hUL2, hLR, hUR, h.2]
  subst hP
  have hpl' : ∀ (P : Plan D), P = pendPlan M l a b U'' L'' → ∀ hOK : P.OK M,
      (Plan.mkMap hOK).IsQ1 ∧ (Plan.mkMap hOK).present + 1 = M.present ∧
      ∃ hS : (Plan.mkMap hOK).IsStd,
        Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 P.step) M) := by
    intro P hP hOK
    subst hP
    have hQ' := hh.mkMap_isQ hOK
    obtain ⟨hS, ⟨I⟩⟩ := hh.glue_peel hOK
    refine ⟨⟨hQ', hh.mkMap_LL hOK⟩, ?_, hS, ⟨I⟩⟩
    have h1 := present_glue hS.1 hQ' .east trivial
    exact h1.symm.trans I.present_eq.symm
  exact hpl' _ hpl hOK

end QMap

end BipolarBusemann

end
