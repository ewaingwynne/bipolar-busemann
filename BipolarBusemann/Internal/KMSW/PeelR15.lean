module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR14

/-!
# The face case: the Euler count and connectivity (packet K5c, part 15)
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

theorem rem_iff (d : D) : (facePlan M l U fwd bwd.length).rem M d ↔
    d ∈ l :: M.UR.take bwd.length ∨ M.B.toCombinatorialMap.edgeInv d ∈ l :: M.UR.take bwd.length := Iff.rfl

theorem edgeInv_mem_C_of_mem_X {x : D} (hx : x ∈ l :: M.UR.take bwd.length) :
    M.B.toCombinatorialMap.edgeInv x ∈ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l] := by
  rcases List.mem_cons.mp hx with rfl | hx
  · simp
  · have := hh.rev
    have h1 : M.B.toCombinatorialMap.edgeInv x ∈ bwd.reverse := by
      rw [this]; exact List.mem_map_of_mem hx
    simp only [List.mem_append, List.mem_singleton]
    exact Or.inl (Or.inr (List.mem_reverse.mp h1))

theorem notC_of_O {d : D} (hd : d ∈ M.outerList) :
    d ∉ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l] := by
  intro hdC
  obtain ⟨hnp, hφ⟩ := (peelCaseAt_eq_face_iff M l).mp hh.hc
  obtain ⟨U', hU⟩ : ∃ U', M.UL = U' ++ [l] := ⟨U, hh.UL⟩
  have hx := hh.isQ.edgeInv_not_mem_outer hh.LL hU hnp
  have hxC : M.B.toCombinatorialMap.edgeInv l ∈ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l] := by simp
  have := hh.cyc.sameCycle hxC hdC
  exact hx (hh.isQ.outer_cycle.mem_of_sameCycle hd this.symm)

/-- The predecessor of `l` on the external cycle. -/
theorem pred_l : ∃ e ∈ U ++ (M.UR.drop bwd.length ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv),
    M.B.toCombinatorialMap.faceSucc e = l := by
  have hO := hh.O_cycle
  by_cases hU : U = []
  · subst hU
    obtain ⟨b1, hb1⟩ : ∃ b1, (M.UR.drop bwd.length ++
        M.LR.reverse.map M.B.toCombinatorialMap.edgeInv).getLast? = some b1 :=
      ⟨_, List.getLast?_eq_getLast_of_ne_nil hh.B_ne⟩
    refine ⟨b1, by simpa using List.mem_of_getLast? hb1, ?_⟩
    exact hO.apply_of_wrap ⟨by rw [List.getLast?_append_of_ne_nil _ hh.B_ne]; exact hb1, by simp⟩
  · obtain ⟨a0, ha0⟩ : ∃ a0, U.getLast? = some a0 := ⟨_, List.getLast?_eq_getLast_of_ne_nil hU⟩
    refine ⟨a0, by simpa using Or.inl (List.mem_of_getLast? ha0), ?_⟩
    exact hO.apply_of_lin (lin_append_left _ (lin_append_cross ha0 (by simp)))

theorem rot_l_kept : ¬ (facePlan M l U fwd bwd.length).rem M
    (M.B.toCombinatorialMap.rot l) := by
  obtain ⟨e, he, hφ⟩ := hh.pred_l
  have : M.B.toCombinatorialMap.rot l = M.B.toCombinatorialMap.edgeInv e := by
    rw [← hφ, Plan.rot_faceSucc]
  rw [this, Plan.rem_edgeInv M]
  refine hh.newOuter_kept e ?_
  rw [hh.newOuter_eq]; simp only [List.mem_append] at he ⊢; tauto

theorem mem_N_of_fwd {d : D} (hd : d ∈ fwd) :
    d ∈ (facePlan M l U fwd bwd.length).newOuter M := by
  rw [hh.newOuter_eq]; simp [hd]

theorem phi_edgeInv_l : M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l) =
    fwd.head hh.fwd_ne := by
  have := hh.C_cycle.apply_of_wrap (a := fwd.head hh.fwd_ne) (b := fwd.head hh.fwd_ne)
  have hC := hh.C_cycle
  refine hC.apply_of_wrap ⟨by simp [List.getLast?_append], by simp [List.head?_append, List.head?_eq_head hh.fwd_ne]⟩

theorem hW : ∀ d, (facePlan M l U fwd bwd.length).rem M d →
    ¬ (facePlan M l U fwd bwd.length).rem M (M.B.toCombinatorialMap.rot d) ∨
      d ∈ M.UR.take bwd.length ∨ M.B.toCombinatorialMap.rot d ∈ M.UR.take bwd.length := by
  intro d hd
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  rcases (hh.rem_iff d).mp hd with hX | hX
  · rcases List.mem_cons.mp hX with rfl | hT
    · left; exact hh.rot_l_kept
    · right; left; exact hT
  · have hdC : d ∈ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l] := by
      have := hh.edgeInv_mem_C_of_mem_X hX
      rwa [hα] at this
    set q := M.B.toCombinatorialMap.faceSucc.symm d with hq
    have hφq : M.B.toCombinatorialMap.faceSucc q = d := by simp [hq]
    have hqC : q ∈ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l] :=
      hh.cyc.mem_of_succ_mem (hφq ▸ hdC)
    have hrot : M.B.toCombinatorialMap.rot d = M.B.toCombinatorialMap.edgeInv q := by
      rw [← hφq, Plan.rot_faceSucc]
    simp only [List.mem_append, List.mem_singleton] at hqC
    rcases hqC with (hqf | hqb) | hql
    · left
      rw [hrot, Plan.rem_edgeInv M]
      exact hh.newOuter_kept q (hh.mem_N_of_fwd hqf)
    · right; right
      have h1 : q ∈ bwd.reverse := List.mem_reverse.mpr hqb
      rw [hh.rev] at h1
      obtain ⟨u, hu, hu'⟩ := List.mem_map.mp h1
      rw [hrot, ← hu', hα]; exact hu
    · exfalso
      rw [hql, hh.phi_edgeInv_l] at hφq
      exact hh.newOuter_kept d (hφq ▸ hh.mem_N_of_fwd (List.head_mem hh.fwd_ne)) hd

theorem mem_O_of_rem {d : D} (hd : d ∈ l :: M.UR.take bwd.length) : d ∈ M.outerList := by
  rw [hh.outer_eq]; simp only [List.mem_append]; exact Or.inl (Or.inr hd)

theorem eulerChar_ge (hOK : (facePlan M l U fwd bwd.length).OK M) :
    2 ≤ (Plan.keptCM hOK).eulerChar := by
  have hO := hh.isQ.outer_cycle
  have hC := hh.cyc
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  refine Plan.two_le_eulerChar_kept hOK hh.junc (M.UR.take bwd.length) hh.hW
    (fun d => d ∈ M.outerList ∨ d ∈ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l])
    (fun d => ⟨fun hd => hd.elim (fun h => Or.inl (hO.mem_of_succ_mem h))
        (fun h => Or.inr (hC.mem_of_succ_mem h)),
      fun hd => hd.elim (fun h => Or.inl (hO.succ_mem h)) (fun h => Or.inr (hC.succ_mem h))⟩)
    ?_ ?_ hh.newOuter_nodup hh.newOuter_kept hh.newOuter_ne [l, M.B.toCombinatorialMap.edgeInv l] ?_
    hh.remE_nodup ?_ hh.isQ.planar.2
  · intro d hd
    rcases (hh.rem_iff d).mp hd with hX | hX
    · exact Or.inl (hh.mem_O_of_rem hX)
    · right
      have := hh.edgeInv_mem_C_of_mem_X hX
      rwa [hα] at this
  · intro d hd
    rw [hh.newOuter_eq] at hd
    simp only [List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · left; rw [hh.outer_eq]; simp [hd]
    · right; simp [hd]
    · left; rw [hh.outer_eq]; simp only [List.mem_append]; exact Or.inr hd
  · intro d hd
    rcases hd with hd | hd
    · exact ⟨l, by simp, hO.sameCycle (hh.mem_O_of_rem (List.mem_cons_self ..)) hd⟩
    · exact ⟨M.B.toCombinatorialMap.edgeInv l, by simp, hC.sameCycle (by simp) hd⟩
  · simp [facePlan, hh.T_length]

end FaceHyp

end QMap

end BipolarBusemann

end
