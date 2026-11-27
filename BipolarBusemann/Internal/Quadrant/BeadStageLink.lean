/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadAssemble
public import BipolarBusemann.Internal.Quadrant.BeadFaceSet
public import BipolarBusemann.Internal.Quadrant.BeadStageMark
public import BipolarBusemann.Internal.Quadrant.BeadStageUnique
public import BipolarBusemann.Internal.Quadrant.BeadRestrictStage
public import BipolarBusemann.Internal.Quadrant.BeadRestrictUnique
public import BipolarBusemann.Internal.Quadrant.BeadLinkIdx
public import BipolarBusemann.Frozen.Infinite.firstBead

/-!
# `BeadStageLink`: the first bead is the class of the stage map (packet G78c, deliverable 5)

If `m + 1` is the first `A_n ∩ B_n` time, the stage `m` has a representative `M'` of `M_{m+1,ℓ,r}` with its marked
dart on `2 · e0` (`e0 = UL_m[0]`).  Then `firstCutIdx ζ = some (|UL_m|, |LR_m|)`, the face set is `{e < m + 1}`
(`sideEdges_eq_lt`), and `M'` is a `KSubDM` of every stage `k ≥ m`; any other candidate is `DIso` to `M'`
(`ksubDM_diso`), so `firstBead ζ` is the class of `M'`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem beadStageLink : BeadStageLink := by
  intro ζ hg m hA hB hmin ℓ r hℓ hr
  obtain ⟨hL, hinf⟩ := hg
  have hcut := firstCutIdx_stage ⟨hL, hinf⟩ hA hB hmin
  have hs := KState.good_stageN ζ m
  have hne : (stageN ζ m).UL ≠ [] := hs.inv.wf.ne
  have hlen : 0 < (stageN ζ m).UL.length := List.length_pos_iff.mpr hne
  set e0 := (stageN ζ m).UL[0] with he0
  have hue : ulEntry ζ 0 = some e0 := by
    rw [ulEntry_at_cut hL hA hB hlen, List.getElem?_eq_getElem hlen]
  have hou : 2 * e0 ∈ (stageN ζ m).outerCycle := by
    simp only [KState.outerCycle, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨e0, List.getElem_mem hlen, rfl⟩))
  obtain ⟨M', K, hK⟩ := exists_marked_rep hL hA hℓ hr hou
  have hP : ∀ e, e ∈ leftBdyEdges ζ (stageN ζ m).UL.length ∪ rightBdyEdges ζ (stageN ζ m).LR.length ↔
      e ∈ (stageN ζ m).UL ∨ e ∈ (stageN ζ m).LR := by
    intro e
    rw [Set.mem_union, leftBdyEdges_at_cut hL hA hB, rightBdyEdges_at_cut]
    rfl
  have hS := sideEdges_eq_lt hL hA hB hP
  have hKS : ∀ k, m ≤ k → Nonempty (KSubDM (stageN ζ k)
      (SideEdgesHalf ζ (leftBdyEdges ζ (stageN ζ m).UL.length ∪
        rightBdyEdges ζ (stageN ζ m).LR.length) true) ∅ (2 * e0) M'.1) := by
    intro k hk
    rw [hS]
    exact ksubDM_of_kiso hL hA K hk (by rw [hK])
  refine ⟨M', ⟨K⟩, ?_⟩
  unfold firstBead
  refine ofRel_eq_of_diso _ M' ⟨_, _, e0, hcut, hue, ?_⟩ ?_
  · filter_upwards [Filter.eventually_ge_atTop m] with k hk using hKS k hk
  · rintro n' ℓ' r' M2 ⟨i, j, e1, hc, hu, hev⟩
    rw [hcut] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
    rw [hue] at hu
    obtain rfl := Option.some.inj hu
    obtain ⟨k, hk1, ⟨K2⟩⟩ := ((Filter.eventually_ge_atTop m).and hev).exists
    obtain ⟨K1⟩ := hKS k hk1
    exact BeadLink.ksubDM_diso K2 K1

end BipolarBusemann.Internal.Quadrant

end
