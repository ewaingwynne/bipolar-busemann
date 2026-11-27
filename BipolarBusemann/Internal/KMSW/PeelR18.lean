module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR17

/-!
# The face case: the source of the peeled map (packet K5c, part 18)
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

namespace FaceHyp

variable {l : D} {U fwd bwd : List D} (hh : FaceHyp M l U fwd bwd)

include hh

theorem tail_fwd_head : dartTailVertex M.B (fwd.head hh.fwd_ne) = dartTailVertex M.B l := by
  rw [← hh.phi_edgeInv_l, FaceShape.vtx_phi, FaceShape.head_edgeInv]

theorem UL_val (hOK : (facePlan M l U fwd bwd.length).OK M) :
    (Plan.mkMap hOK).UL.map Subtype.val = U ++ fwd :=
  Plan.map_val_liftKept_of (M := M) (P := facePlan M l U fwd bwd.length) (l := U ++ fwd) (fun d hd => by
    simp only [List.mem_append] at hd
    rcases hd with hd | hd
    · exact hh.newOuter_kept d (by rw [hh.newOuter_eq]; simp [hd])
    · exact hh.fwd_kept d hd)

theorem UR_val (hOK : (facePlan M l U fwd bwd.length).OK M) :
    (Plan.mkMap hOK).UR.map Subtype.val = M.UR.drop bwd.length :=
  Plan.map_val_liftKept_of (M := M) (P := facePlan M l U fwd bwd.length) (l := M.UR.drop bwd.length)
    (fun d hd => hh.newOuter_kept d (by rw [hh.newOuter_eq]; simp [hd]))

theorem LR_val (hOK : (facePlan M l U fwd bwd.length).OK M) :
    (Plan.mkMap hOK).LR.map Subtype.val = M.LR :=
  Plan.map_val_liftKept_of (M := M) (P := facePlan M l U fwd bwd.length) (l := M.LR) (fun d hd => by
    intro hr
    apply hh.newOuter_kept (M.B.toCombinatorialMap.edgeInv d)
    · rw [hh.newOuter_eq]
      simp only [List.mem_append, List.mem_map, List.mem_reverse]
      exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
    · exact (Plan.rem_edgeInv M _ d).mpr hr)

theorem mkMap_UL_ne (hOK : (facePlan M l U fwd bwd.length).OK M) : (Plan.mkMap hOK).UL ≠ [] := by
  intro h0
  have := hh.UL_val hOK
  rw [h0] at this
  simp at this
  exact hh.fwd_ne this.2

theorem source_kept (hOK : (facePlan M l U fwd bwd.length).OK M) :
    ∃ u : MapVertex (Plan.mkMap hOK).B, FaceShape.IsSrc (Plan.mkMap hOK).B u ∧
      (∀ w, FaceShape.IsSrc (Plan.mkMap hOK).B w → w = u) ∧
      ∀ d, (Plan.mkMap hOK).UL.head? = some d → dartTailVertex (Plan.mkMap hOK).B d = u := by
  obtain ⟨uM, hsrc, huniq, hhead⟩ := hh.isQ.source
  have hm : ∀ d, ¬ M.B.missing d := hh.isQ.noMissing
  obtain ⟨d', rest, hd'⟩ := List.exists_cons_of_ne_nil (hh.mkMap_UL_ne hOK)
  have hd'hd : (Plan.mkMap hOK).UL.head? = some d' := by rw [hd']; rfl
  have hv := hh.UL_val hOK
  have hd'M : dartTailVertex M.B d'.1 = uM := by
    by_cases hU : U = []
    · subst hU
      rw [hd'] at hv
      simp only [List.map_cons, List.nil_append] at hv
      have : d'.1 = fwd.head hh.fwd_ne := by
        rcases fwd with _ | ⟨f0, fr⟩
        · exact absurd rfl hh.fwd_ne
        · simpa using (List.cons.inj hv).1
      rw [this, hh.tail_fwd_head]
      exact hhead l (by rw [hh.UL]; rfl)
    · apply hhead
      rw [hd'] at hv
      rw [hh.UL]
      obtain ⟨a0, U', rfl⟩ := List.exists_cons_of_ne_nil hU
      simp only [List.map_cons, List.cons_append] at hv
      have := (List.cons.inj hv).1
      simp [this]
  have hsrc' : FaceShape.IsSrc M.B (dartTailVertex M.B d'.1) := by rw [hd'M]; exact hsrc
  refine ⟨dartTailVertex (Plan.mkMap hOK).B d', ?_, ?_, ?_⟩
  · exact (Plan.keptB_isSrc_iff hOK hh.junc d').mpr (fun y hy =>
      FaceShape.source_all_tail hm hsrc' hy)
  · intro w hw
    induction w using Quotient.inductionOn with
    | h x =>
      have hw' := (Plan.keptB_isSrc_iff hOK hh.junc x).mp hw
      have hfin : M.B.toCombinatorialMap.rot.SameCycle x.1 d'.1 →
          Quotient.mk (Equiv.Perm.SameCycle.setoid (Plan.keptCM hOK).rot) x =
            dartTailVertex (Plan.mkMap hOK).B d' := fun hs =>
        (FaceShape.vtx_eq_iff (Plan.keptB hOK) x d').mpr ((Plan.sameCycle_keptRot_iff hh.junc x d').mpr hs)
      by_cases hall : ∀ y, M.B.toCombinatorialMap.rot.SameCycle x.1 y →
          ¬ (facePlan M l U fwd bwd.length).rem M y
      · apply hfin
        have hsM : FaceShape.IsSrc M.B (dartTailVertex M.B x.1) := by
          by_contra hns
          obtain ⟨y, hxy, hy⟩ := (FaceShape.notSource_iff hm x.1).mp hns
          exact hy (hw' ⟨y, hall y hxy⟩ hxy)
        have h1 := huniq _ hsM
        exact (FaceShape.vtx_eq_iff M.B _ _).mp (h1.trans hd'M.symm)
      · simp only [not_forall, not_not] at hall
        obtain ⟨r, hxr, hr⟩ := hall
        obtain ⟨y, hy, hky, hry⟩ := exists_boundary hr x.2 hxr.symm
        have hxy : M.B.toCombinatorialMap.rot.SameCycle x.1 y := hxr.trans hry
        rcases hh.boundary hy hky with hyl | ⟨fl, hfl, hφ⟩
        · by_cases hU : U = []
          · apply hfin
            subst hU
            have h1 : dartTailVertex M.B y = uM := hhead y (by rw [hh.UL, hyl]; rfl)
            exact hxy.trans ((FaceShape.vtx_eq_iff M.B _ _).mp (h1.trans hd'M.symm))
          · exfalso
            obtain ⟨a0, ha0⟩ : ∃ a0, U.getLast? = some a0 := ⟨_, List.getLast?_eq_getLast_of_ne_nil hU⟩
            have hφa : M.B.toCombinatorialMap.faceSucc a0 = y := by
              rw [hyl]
              exact hh.O_cycle.apply_of_lin (lin_append_left _ (lin_append_cross ha0 (by simp)))
            have hrot : M.B.toCombinatorialMap.rot y = M.B.toCombinatorialMap.edgeInv a0 := by
              rw [← hφa, Plan.rot_faceSucc]
            have ha0U : a0 ∈ U := List.mem_of_getLast? ha0
            have hk : ¬ (facePlan M l U fwd bwd.length).rem M (M.B.toCombinatorialMap.edgeInv a0) := by
              rw [Plan.rem_edgeInv M]
              exact hh.newOuter_kept a0 (by rw [hh.newOuter_eq]; simp [ha0U])
            have hsc : M.B.toCombinatorialMap.rot.SameCycle y (M.B.toCombinatorialMap.edgeInv a0) := by
              rw [← hrot]
              exact Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _)
            have := hw' ⟨_, hk⟩ (hxy.trans hsc)
            exact (hh.isQ.tail_edgeInv_iff a0).mp this (hh.isQ.fwd a0 (by rw [hh.UL]; simp [ha0U]))
        · exfalso
          have hrot : M.B.toCombinatorialMap.rot y = M.B.toCombinatorialMap.edgeInv fl := by
            rw [← hφ, Plan.rot_faceSucc]
          have hflk := hh.fwd_kept fl (List.mem_of_getLast? hfl)
          have hk : ¬ (facePlan M l U fwd bwd.length).rem M (M.B.toCombinatorialMap.edgeInv fl) := by
            rw [Plan.rem_edgeInv M]; exact hflk
          have hsc : M.B.toCombinatorialMap.rot.SameCycle y (M.B.toCombinatorialMap.edgeInv fl) := by
            rw [← hrot]
            exact Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _)
          have := hw' ⟨_, hk⟩ (hxy.trans hsc)
          exact (hh.isQ.tail_edgeInv_iff fl).mp this (hh.fwd_tail fl (List.mem_of_getLast? hfl))
  · intro d hd
    have : d = d' := by rw [hd'] at hd; simpa using hd.symm
    rw [this]

end FaceHyp

end QMap

end BipolarBusemann

end
