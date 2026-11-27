module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR16

/-!
# The face case: the boundary of the deleted darts (packet K5c, part 17)

A deleted dart `y` whose rotation successor survives is either `l` or the first dart of the backward run
(`φ` of the last forward dart): `FaceHyp.boundary`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

/-- In a rotation orbit containing a deleted dart and a surviving dart, there is a deleted dart whose rotation
successor survives. -/
theorem exists_boundary {P : Plan D} {r x : D} (hr : P.rem M r) (hx : ¬ P.rem M x)
    (hrx : M.B.toCombinatorialMap.rot.SameCycle r x) :
    ∃ y, P.rem M y ∧ ¬ P.rem M (M.B.toCombinatorialMap.rot y) ∧
      M.B.toCombinatorialMap.rot.SameCycle r y := by
  classical
  obtain ⟨n, hn⟩ := hrx.exists_nat_pow_eq
  have hex : ∃ k : ℕ, ¬ P.rem M ((M.B.toCombinatorialMap.rot ^ k) r) := ⟨n, by rw [hn]; exact hx⟩
  set k := Nat.find hex with hk
  have hk1 : ¬ P.rem M ((M.B.toCombinatorialMap.rot ^ k) r) := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0] at hk1; simp at hk1; exact hk1 hr
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨(M.B.toCombinatorialMap.rot ^ j) r, ?_, ?_, ⟨j, by simp⟩⟩
  · have := Nat.find_min hex (show j < k by omega)
    exact not_not.mp this
  · rw [hj] at hk1
    rw [pow_succ', Equiv.Perm.mul_apply] at hk1
    exact hk1

namespace FaceHyp

variable {l : D} {U fwd bwd : List D} (hh : FaceHyp M l U fwd bwd)

include hh

theorem rem_of_Y {d : D} (hd : d ∈ bwd ++ [M.B.toCombinatorialMap.edgeInv l]) :
    (facePlan M l U fwd bwd.length).rem M d := by
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  rcases List.mem_append.mp hd with hd | hd
  · have h1 : d ∈ bwd.reverse := List.mem_reverse.mpr hd
    rw [hh.rev] at h1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
    exact Or.inr (by rw [hα]; exact List.mem_cons_of_mem _ hu)
  · rw [List.mem_singleton.mp hd]
    exact Or.inr (by rw [hα]; exact List.mem_cons_self ..)

theorem fwd_notY {d : D} (hd : d ∈ fwd) : d ∉ bwd ++ [M.B.toCombinatorialMap.edgeInv l] :=
  fun h => hh.fwd_kept d hd (hh.rem_of_Y h)

/-- **The boundary of the deleted darts.** -/
theorem boundary {y : D} (hy : (facePlan M l U fwd bwd.length).rem M y)
    (hk : ¬ (facePlan M l U fwd bwd.length).rem M (M.B.toCombinatorialMap.rot y)) :
    y = l ∨ ∃ fl, fwd.getLast? = some fl ∧ M.B.toCombinatorialMap.faceSucc fl = y := by
  set q := M.B.toCombinatorialMap.faceSucc.symm y with hq
  have hφq : M.B.toCombinatorialMap.faceSucc q = y := by simp [hq]
  have hrot : M.B.toCombinatorialMap.rot y = M.B.toCombinatorialMap.edgeInv q := by
    rw [← hφq, Plan.rot_faceSucc]
  have hqk : ¬ (facePlan M l U fwd bwd.length).rem M q := by
    intro hr; apply hk; rw [hrot]; exact Plan.rem_of_edgeInv hr
  have hyOC : y ∈ M.outerList ∨ y ∈ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l] := by
    rcases (hh.rem_iff y).mp hy with hX | hX
    · exact Or.inl (hh.mem_O_of_rem hX)
    · right
      have := hh.edgeInv_mem_C_of_mem_X hX
      rwa [M.B.toCombinatorialMap.edgeInv_invol] at this
  have hqOC : q ∈ M.outerList ∨ q ∈ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l] := by
    rcases hyOC with h | h
    · exact Or.inl (hh.isQ.outer_cycle.mem_of_succ_mem (hφq ▸ h))
    · exact Or.inr (hh.cyc.mem_of_succ_mem (hφq ▸ h))
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  have hUN : ∀ d ∈ U, ¬ (facePlan M l U fwd bwd.length).rem M d := fun d hd =>
    hh.newOuter_kept d (by rw [hh.newOuter_eq]; simp [hd])
  have hBN : ∀ d ∈ M.UR.drop bwd.length ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv,
      ¬ (facePlan M l U fwd bwd.length).rem M d := fun d hd =>
    hh.newOuter_kept d (by rw [hh.newOuter_eq]; simp only [List.mem_append] at hd ⊢; tauto)
  have hXr : ∀ d ∈ l :: M.UR.take bwd.length, (facePlan M l U fwd bwd.length).rem M d :=
    fun d hd => Or.inl hd
  rcases hqOC with hqO | hqC
  · -- `q` on the external cycle
    left
    have hyO : y ∈ M.outerList := hφq ▸ hh.isQ.outer_cycle.succ_mem hqO
    have hO := hh.O_cycle
    rw [hh.outer_eq] at hqO hyO
    have hyU : y ∉ U := fun h => hUN y h hy
    have hyB : y ∉ M.UR.drop bwd.length ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv :=
      fun h => hBN y h hy
    have hqX : q ∉ l :: M.UR.take bwd.length := fun h => hqk (hXr q h)
    obtain ⟨xl, yh, hxl, -, -⟩ := hh.junc_data
    rcases hO.lin_or_wrap (e := q) hqO with hl | hw
    · rw [hφq] at hl
      rcases lin_append hl with h1 | h1 | ⟨h1, h2⟩
      · rcases lin_append h1 with h3 | h3 | ⟨h3, h4⟩
        · obtain ⟨pre, suf, rfl⟩ := h3
          exact absurd (by simp) hyU
        · obtain ⟨pre, suf, he⟩ := h3
          exact absurd (by rw [he]; simp) hqX
        · simpa using h4.symm
      · obtain ⟨pre, suf, he⟩ := h1
        exact absurd (by rw [he]; simp) hyB
      · have : (U ++ (l :: M.UR.take bwd.length)).getLast? = some xl := by
          rw [List.getLast?_append_of_ne_nil _ (by simp)]; exact hxl
        rw [this] at h1
        exact absurd (Option.some.inj h1 ▸ List.mem_of_getLast? hxl) hqX
    · rw [hφq] at hw
      by_cases hU : U = []
      · subst hU
        have h2 := hw.2
        simpa using h2.symm
      · obtain ⟨a0, ha0⟩ : ∃ a0, U.head? = some a0 := ⟨_, List.head?_eq_head hU⟩
        have h2 := hw.2
        simp only [List.head?_append, ha0, Option.some_or] at h2
        exact absurd (Option.some.inj h2 ▸ List.mem_of_mem_head? ha0) hyU
  · right
    have hC := hh.C_cycle
    have hqY : q ∉ bwd ++ [M.B.toCombinatorialMap.edgeInv l] := fun h => hqk (hh.rem_of_Y h)
    have hqf : q ∈ fwd := by
      simp only [List.mem_append, List.mem_singleton] at hqC hqY
      tauto
    have hyf : y ∉ fwd := fun h => hh.fwd_kept y h hy
    rcases hC.lin_or_wrap (e := q) (by simp [hqf]) with hl | hw
    · rw [hφq] at hl
      rcases lin_append hl with h1 | h1 | ⟨h1, h2⟩
      · obtain ⟨pre, suf, he⟩ := h1
        exact absurd (by rw [he]; simp) hyf
      · obtain ⟨pre, suf, he⟩ := h1
        exact absurd (by rw [he]; simp) hqY
      · exact ⟨q, h1, hφq⟩
    · rw [hφq] at hw
      have h1 := hw.1
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at h1
      simp at h1
      exact absurd (by simp [← h1]) hqY

end FaceHyp

end QMap

end BipolarBusemann

end
