module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.Straddle

/-!
# Lemma 2.13, submap: conjuncts (F5) and (F6) (packet IN6)

`β^L_n` has times `< n` and `β^R_n` times `> n`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

/-- (F5). -/
theorem betaL_lt {ξ : ℤ → Step} (hO : OscZ ξ) (n : ℤ) (k : ℕ+) (t : ℤ)
    (h : betaL ξ n k = some t) : t < n := by
  obtain ⟨a, ha, han⟩ := ((bdy_E3 ξ hO n k t h).and (eventually_le_atBot n)).exists
  obtain ⟨e, he, hpt⟩ := Option.bind_eq_some_iff.mp ha
  set N := (n - a).toNat with hN
  obtain ⟨i, hk, hit⟩ := exists_of_planeEdgeTime hpt
  obtain ⟨hiN, hli⟩ := edgeTime_some _ hk
  by_contra hlt
  have hiN' : i = N := by omega
  rw [hiN'] at hli
  have hnd : ((stage ξ a N).UL.reverse).Nodup := List.nodup_reverse.mpr (ul_nodup _ _)
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have hact : (stage ξ a N).UL.reverse[0]? = some (lamId (shiftSeq ξ a) N) := by
    have : (stage ξ a N).UL.reverse[0]? = (stage ξ a N).UL.getLast? := by
      rw [← List.head?_eq_getElem?, List.head?_reverse]
    rw [this]
    show (stageN (shiftSeq ξ a) N).UL.getLast? = some (stageN (shiftSeq ξ a) N).active
    unfold KState.active
    cases hx : (stageN (shiftSeq ξ a) N).UL.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hx) (inv_stage ξ a N).wf.ne
    | some x => simp
  rw [← hli] at he
  have h1 := List.getElem?_eq_some_iff.mp he
  have h2 := List.getElem?_eq_some_iff.mp hact
  obtain ⟨hk1', hk1''⟩ := h1
  obtain ⟨hk2', hk2''⟩ := h2
  have := (List.Nodup.getElem_inj_iff hnd).mp (hk1''.trans hk2''.symm)
  omega

/-- (F6). -/
theorem betaR_gt {ξ : ℤ → Step} (hO : OscZ ξ) (n : ℤ) (k : ℕ+) (t : ℤ)
    (h : betaR ξ n k = some t) : n < t := by
  have hU3 := bdy_U3 ξ hO n
  have : t ∈ {t | ∃ k : ℕ+, betaR ξ n k = some t} := ⟨k, h⟩
  rw [← hU3] at this
  obtain ⟨a, han, hmem⟩ := this
  obtain ⟨i, hNi, -, hti⟩ := urTimes_spec hmem
  omega

end BipolarBusemann

end
