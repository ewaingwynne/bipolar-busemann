module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQMissGlue
public import BipolarBusemann.Internal.KMSW.PeelQOK
public import BipolarBusemann.Internal.KMSW.GluePresent

/-!
# The case `missingize`: all results (packet K5b, part 7)

`missingize_result`: for a plan of shape `planAt M l` with `peelCaseAt M l = missingize`, the peeled map is in `Q1`,
standard, has one present edge fewer, and gluing the peeled step back gives a map isomorphic to `M`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

theorem missingize_result (h : M.IsQ1) {l : D} (hUL : M.UL.getLast? = some l)
    (hc : peelCaseAt M l = .missingize) (P : Plan D) (hP : P = planAt M l) (hOK : P.OK M) :
    (Plan.mkMap hOK).IsQ1 ∧ (Plan.mkMap hOK).present + 1 = M.present ∧
      ∃ hS : (Plan.mkMap hOK).IsStd,
        Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 P.step) M) := by
  subst hP
  obtain ⟨hOK', hstep, hS, ⟨I⟩⟩ := peel_missingize h.1 h.2 hUL hc
  obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp hUL
  have hcc := (peelCaseAt_eq_missingize_iff M l).mp hc
  have hN := missN_isQ h.1 h.2 hU hcc.1 hcc.2
  have hNstd : (missN M l).IsStd := hN.isStd
  have hQ : (Plan.mkMap hOK).IsQ := I.symm.isQ hS hN
  have hLLN : (missN M l).LL = [] := h.2
  have hI2 : QIso (glue (Plan.mkMap hOK) hS.1 .east) (glue (missN M l) hNstd.1 .east) :=
    glueQIso I hS.1 hNstd.1 .east
  have hI3 := glueMissIso h.1 hU hNstd.1
  have hpres : (missN M l).present + 1 = M.present := by
    have h1 := present_glue hNstd.1 hN .east trivial
    exact h1.symm.trans hI3.present_eq.symm
  refine ⟨⟨hQ, ?_⟩, ?_, hS, ?_⟩
  · have := I.symm.LL_eq_nil.mpr hLLN
    exact this
  · rw [show (Plan.mkMap hOK).present = (missN M l).present from I.present_eq.symm]; exact hpres
  · rw [hstep]
    exact ⟨hI2.trans hI3⟩

end QMap

end BipolarBusemann

end
