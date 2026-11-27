module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR6

/-!
# The pendant case of `peel_isQ1`: poles and assembly (packet K5c, part 7)

Poles of the peeled map are read on the rotation orbits of `M` that contain a surviving dart
(`keptB_isSnk_iff`, `keptB_isSrc_iff`).  `PendHyp.mkMap_isQ` assembles `IsQ` of the peeled map.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {P : Plan D}

theorem eq_of_sameCycle_fixed {π : Equiv.Perm D} {z x : D} (hz : π z = z) (h : π.SameCycle x z) :
    x = z := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have : ∀ n : ℕ, (π ^ n) z = z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hz]
  have h2 := h.symm.exists_nat_pow_eq
  obtain ⟨m, hm⟩ := h2
  rw [this m] at hm
  exact hm.symm

namespace Plan

theorem keptB_isSnk_iff (h : P.OK M) (hJ : Junc M P) (x : P.Kept M) :
    FaceShape.IsSnk (keptB h) (dartTailVertex (keptB h) x) ↔
      ∀ y : P.Kept M, M.B.toCombinatorialMap.rot.SameCycle x.1 y.1 → ¬ M.B.tail y.1 := by
  have hm : ∀ d, ¬ (keptB h).missing d := fun _ hd => hd
  have := FaceShape.notSink_iff hm x
  constructor
  · intro hs y hxy hy
    exact this.mpr ⟨y, (sameCycle_keptRot_iff hJ x y).mpr hxy, hy⟩ hs
  · intro hs
    by_contra hns
    obtain ⟨y, hxy, hy⟩ := this.mp hns
    exact hs y ((sameCycle_keptRot_iff hJ x y).mp hxy) hy

theorem keptB_isSrc_iff (h : P.OK M) (hJ : Junc M P) (x : P.Kept M) :
    FaceShape.IsSrc (keptB h) (dartTailVertex (keptB h) x) ↔
      ∀ y : P.Kept M, M.B.toCombinatorialMap.rot.SameCycle x.1 y.1 → M.B.tail y.1 := by
  have hm : ∀ d, ¬ (keptB h).missing d := fun _ hd => hd
  have := FaceShape.notSource_iff hm x
  constructor
  · intro hs y hxy
    by_contra hy
    exact this.mpr ⟨y, (sameCycle_keptRot_iff hJ x y).mpr hxy, hy⟩ hs
  · intro hs
    by_contra hns
    obtain ⟨y, hxy, hy⟩ := this.mp hns
    exact hy (hs y ((sameCycle_keptRot_iff hJ x y).mp hxy))

end Plan

namespace PendHyp

variable {l a b : D} {U L : List D} (hh : PendHyp M l a b U L)

include hh

theorem l_rem : (pendPlan M l a b U L).rem M l := (hh.rem_iff l).mpr (Or.inl rfl)

theorem edgeInv_l_rem : (pendPlan M l a b U L).rem M (M.B.toCombinatorialMap.edgeInv l) :=
  (hh.rem_iff _).mpr (Or.inr rfl)

theorem tail_l : M.B.tail l := hh.isQ.fwd l (by simp [hh.UL])

theorem tail_a : M.B.tail a := hh.isQ.fwd a (by simp [hh.UL])

theorem tail_b : M.B.tail b := hh.isQ.fwd b (by simp [hh.LR])

/-- The darts of the orbit of the pendant top. -/
theorem orbit_edgeInv_l {x : D} (hx : M.B.toCombinatorialMap.rot.SameCycle x (M.B.toCombinatorialMap.edgeInv l)) :
    x = M.B.toCombinatorialMap.edgeInv l := eq_of_sameCycle_fixed hh.rot_edgeInv_l hx

theorem source_kept (hOK : (pendPlan M l a b U L).OK M) :
    ∃ u : MapVertex (Plan.mkMap hOK).B, FaceShape.IsSrc (Plan.mkMap hOK).B u ∧
      (∀ w, FaceShape.IsSrc (Plan.mkMap hOK).B w → w = u) ∧
      ∀ d, (Plan.mkMap hOK).UL.head? = some d → dartTailVertex (Plan.mkMap hOK).B d = u := by
  obtain ⟨uM, hsrc, huniq, hhead⟩ := hh.isQ.source
  have hm : ∀ d, ¬ M.B.missing d := hh.isQ.noMissing
  have hv := Plan.map_val_liftKept_of (M := M) (P := pendPlan M l a b U L)
    (l := U ++ [a]) (fun d hd => hh.newOuter_kept d (by rw [hh.newOuter_eq]; simp at hd ⊢; tauto))
  have hULm : (Plan.mkMap hOK).UL = Plan.liftKept M (pendPlan M l a b U L) (U ++ [a]) := rfl
  have hne : (Plan.mkMap hOK).UL ≠ [] := by
    intro h0
    have := hULm.symm.trans h0
    rw [this] at hv; simp at hv
  obtain ⟨d', rest, hd'⟩ := List.exists_cons_of_ne_nil hne
  have hhd : ∀ d, (Plan.mkMap hOK).UL.head? = some d → M.UL.head? = some d.1 := by
    intro d hd
    rw [hd'] at hd
    have hd2 : d' = d := by simpa using hd
    subst hd2
    rw [hULm.symm.trans hd'] at hv
    rw [hh.UL]
    have : U ++ [a] = d'.1 :: rest.map Subtype.val := by rw [← hv]; simp
    have e : U ++ [a, l] = (U ++ [a]) ++ [l] := by simp
    rw [e, this]; simp
  have hsrc' : FaceShape.IsSrc M.B (dartTailVertex M.B d'.1) := by
    rw [hhead d'.1 (hhd d' (by rw [hd']; rfl))]; exact hsrc
  refine ⟨dartTailVertex (Plan.mkMap hOK).B d', ?_, ?_, ?_⟩
  · exact (Plan.keptB_isSrc_iff hOK hh.junc d').mpr (fun y hy =>
      FaceShape.source_all_tail hm hsrc' hy)
  · intro w hw
    induction w using Quotient.inductionOn with
    | h x =>
      have hw' := (Plan.keptB_isSrc_iff hOK hh.junc x).mp hw
      by_cases hxl : M.B.toCombinatorialMap.rot.SameCycle x.1 l
      · exfalso
        have hrl : M.B.toCombinatorialMap.rot.SameCycle x.1 (M.B.toCombinatorialMap.edgeInv a) := by
          rw [← hh.rot_l]
          exact hxl.trans (Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _))
        have hy := hw' ⟨M.B.toCombinatorialMap.edgeInv a, fun hr => hh.a_kept ((Plan.rem_edgeInv M _ a).mp hr)⟩
          hrl
        exact (hh.isQ.tail_edgeInv_iff a).mp hy hh.tail_a
      · have hallk : ∀ y, M.B.toCombinatorialMap.rot.SameCycle x.1 y → ¬ (pendPlan M l a b U L).rem M y := by
          intro y hxy hr
          rcases (hh.rem_iff y).mp hr with rfl | rfl
          · exact hxl hxy
          · exact x.2 ((hh.rem_iff x.1).mpr (Or.inr (hh.orbit_edgeInv_l hxy)))
        have hsM : FaceShape.IsSrc M.B (dartTailVertex M.B x.1) := by
          by_contra hns
          obtain ⟨y, hxy, hy⟩ := (FaceShape.notSource_iff hm x.1).mp hns
          exact hy (hw' ⟨y, hallk y hxy⟩ hxy)
        have h1 := huniq _ hsM
        have h2 := hhead d'.1 (hhd d' (by rw [hd']; rfl))
        have h3 : M.B.toCombinatorialMap.rot.SameCycle x.1 d'.1 :=
          (FaceShape.vtx_eq_iff M.B _ _).mp (h1.trans h2.symm)
        exact (FaceShape.vtx_eq_iff (Plan.keptB hOK) x d').mpr
          ((Plan.sameCycle_keptRot_iff hh.junc x d').mpr h3)
  · intro d hd
    have : d = d' := by rw [hd'] at hd; simpa using hd.symm
    rw [this]

theorem mkMap_UR (hOK : (pendPlan M l a b U L).OK M) : (Plan.mkMap hOK).UR = [] := by
  simp [Plan.mkMap, pendPlan, Plan.liftKept]

theorem phi_edgeInv_l : M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l) =
    M.B.toCombinatorialMap.edgeInv b := by
  have hO := hh.isQ.outer_cycle
  rw [hh.outer_eq] at hO
  refine hO.apply_of_lin (lin_append_cross (A := (U ++ [a]) ++ [l, M.B.toCombinatorialMap.edgeInv l])
    (B := M.B.toCombinatorialMap.edgeInv b :: L.reverse.map M.B.toCombinatorialMap.edgeInv) ?_ ?_) <;>
    simp

theorem sink_kept (hOK : (pendPlan M l a b U L).OK M) :
    ∃ t : MapVertex (Plan.mkMap hOK).B, FaceShape.IsSnk (Plan.mkMap hOK).B t ∧
      (∀ w, FaceShape.IsSnk (Plan.mkMap hOK).B w → w = t) ∧
      ∀ d, ((Plan.mkMap hOK).UL ++ (Plan.mkMap hOK).UR).getLast? = some d →
        dartHeadVertex (Plan.mkMap hOK).B d = t := by
  obtain ⟨tM, hsnk, huniq, hlast⟩ := hh.isQ.sink
  have hm : ∀ d, ¬ M.B.missing d := hh.isQ.noMissing
  have ha' : ¬ (pendPlan M l a b U L).rem M (M.B.toCombinatorialMap.edgeInv a) :=
    fun hr => hh.a_kept ((Plan.rem_edgeInv M _ a).mp hr)
  have hrotl : M.B.toCombinatorialMap.rot l = M.B.toCombinatorialMap.edgeInv a := hh.rot_l
  have hlsame : ∀ x : D, M.B.toCombinatorialMap.rot.SameCycle x l →
      M.B.toCombinatorialMap.rot.SameCycle x (M.B.toCombinatorialMap.edgeInv a) := by
    intro x hx; rw [← hrotl]
    exact hx.trans (Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _))
  refine ⟨dartTailVertex (Plan.mkMap hOK).B ⟨_, ha'⟩, ?_, ?_, ?_⟩
  · refine (Plan.keptB_isSnk_iff hOK hh.junc ⟨_, ha'⟩).mpr ?_
    intro y hy hty
    have hn : ¬ M.B.tail (M.B.toCombinatorialMap.rot⁻¹ l) := by
      rw [← FaceShape.phi_edgeInv_eq_rot_inv, hh.phi_edgeInv_l]
      exact fun h' => (hh.isQ.tail_edgeInv_iff b).mp h' hh.tail_b
    have hp : ¬ M.B.tail (M.B.toCombinatorialMap.rot l) := by
      rw [hrotl]; exact fun h' => (hh.isQ.tail_edgeInv_iff a).mp h' hh.tail_a
    have hy' : M.B.toCombinatorialMap.rot.SameCycle l y.1 := by
      have : M.B.toCombinatorialMap.rot.SameCycle l (M.B.toCombinatorialMap.edgeInv a) := by
        rw [← hrotl]; exact Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _)
      exact this.trans hy
    have := FaceShape.unique_out_of_isolated (fsHyp_of_isQ hh.isQ) hh.tail_l hn hp hy' hty
    exact y.2 ((hh.rem_iff y.1).mpr (Or.inl this))
  · intro w hw
    induction w using Quotient.inductionOn with
    | h x =>
      have hw' := (Plan.keptB_isSnk_iff hOK hh.junc x).mp hw
      by_cases hxl : M.B.toCombinatorialMap.rot.SameCycle x.1 l
      · exact (FaceShape.vtx_eq_iff (Plan.keptB hOK) x ⟨_, ha'⟩).mpr
          ((Plan.sameCycle_keptRot_iff hh.junc x ⟨_, ha'⟩).mpr (hlsame _ hxl))
      · exfalso
        have hallk : ∀ y, M.B.toCombinatorialMap.rot.SameCycle x.1 y →
            ¬ (pendPlan M l a b U L).rem M y := by
          intro y hxy hr
          rcases (hh.rem_iff y).mp hr with rfl | rfl
          · exact hxl hxy
          · exact x.2 ((hh.rem_iff x.1).mpr (Or.inr (hh.orbit_edgeInv_l hxy)))
        have hsM : FaceShape.IsSnk M.B (dartTailVertex M.B x.1) := by
          by_contra hns
          obtain ⟨y, hxy, hy⟩ := (FaceShape.notSink_iff hm x.1).mp hns
          exact hw' ⟨y, hallk y hxy⟩ hxy hy
        have h1 := huniq _ hsM
        have h2 := hlast l (by simp [hh.UL, hh.UR])
        have h3 : M.B.toCombinatorialMap.rot.SameCycle x.1 (M.B.toCombinatorialMap.edgeInv l) :=
          (FaceShape.vtx_eq_iff M.B _ _).mp (h1.trans h2.symm)
        exact x.2 ((hh.rem_iff x.1).mpr (Or.inr (hh.orbit_edgeInv_l h3)))
  · intro d hd
    have hv := Plan.map_val_liftKept_of (M := M) (P := pendPlan M l a b U L)
      (l := U ++ [a]) (fun d hd => hh.newOuter_kept d (by rw [hh.newOuter_eq]; simp at hd ⊢; tauto))
    rw [hh.mkMap_UR hOK, List.append_nil] at hd
    have hd1 : (U ++ [a]).getLast? = some d.1 := by
      rw [← hv, List.getLast?_map]
      show (Option.map Subtype.val (Plan.liftKept M (pendPlan M l a b U L) (U ++ [a])).getLast?) = _
      have : (Plan.mkMap hOK).UL.getLast? = some d := hd
      have e : (Plan.mkMap hOK).UL = Plan.liftKept M (pendPlan M l a b U L) (U ++ [a]) := rfl
      rw [e] at this
      rw [this]; rfl
    have hd2 : d.1 = a := by simpa using hd1.symm
    show Quotient.mk _ _ = Quotient.mk _ _
    congr 1
    exact Subtype.ext (by show M.B.toCombinatorialMap.edgeInv d.1 = _; rw [hd2])

end PendHyp

end QMap

end BipolarBusemann

end
