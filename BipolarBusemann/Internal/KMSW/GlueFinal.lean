module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QMap
public import BipolarBusemann.Internal.KMSW.GlueCyc
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen

/-!
# Final marked maps are bipolar maps (packet K4b)

For `M : QMap (Fin N)` with `IsFinal M`, the completed map `M.B` is a bipolar map (`IsBipolar`), and the
lengths of the left and right boundary of the external face are `|UL|` and `|LR|`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {N : ℕ} {M : QMap (Fin N)}

/-- For `IsQ`, the dart `d` is on the external face iff it is in `outerList`. -/
theorem IsQ.isOuter_iff (h : M.IsQ) (d : Fin N) : M.B.IsOuter d ↔ d ∈ M.outerList :=
  (h.outer_cycle.sameCycle_iff h.outer_mem).trans Iff.rfl

theorem IsFinal.outerList_eq (h : M.IsFinal) :
    M.outerList = M.UL ++ M.LR.reverse.map M.B.edgeInv := by
  obtain ⟨-, hUR, hLL⟩ := h
  simp [outerList, hUR, hLL]

/-- A final marked map is a bipolar map. -/
theorem isBipolar_of_isFinal (h : M.IsFinal) : IsBipolar M.B := by
  have hq := h.1
  refine ⟨hq.noMissing, hq.planar, hq.acyclic, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hu', -⟩ := hq.source
    exact ⟨u, hu, hu'⟩
  · obtain ⟨t, ht, ht', -⟩ := hq.sink
    exact ⟨t, ht, ht'⟩
  · intro v hv
    obtain ⟨u, hu, hu', hu''⟩ := hq.source
    obtain ⟨d, hd⟩ : ∃ d, M.UL.head? = some d := by
      cases hl : M.UL with
      | nil => exact absurd hl hq.ul_ne
      | cons a l => exact ⟨a, rfl⟩
    refine ⟨d, ?_, by rw [hu'' d hd, hu' v hv]⟩
    rw [hq.isOuter_iff]
    have : d ∈ M.UL := List.mem_of_mem_head? hd
    simp [outerList, this]
  · intro v hv
    obtain ⟨t, ht, ht', ht''⟩ := hq.sink
    obtain ⟨d, hd⟩ : ∃ d, (M.UL ++ M.UR).getLast? = some d := by
      cases hl : M.UL ++ M.UR with
      | nil => exact absurd (List.append_eq_nil_iff.mp hl).1 hq.ul_ne
      | cons a l => exact ⟨(a :: l).getLast (by simp), by simp [List.getLast?_eq_some_getLast]⟩
    have hdm : d ∈ M.UL ++ M.UR := List.mem_of_getLast? hd
    refine ⟨M.B.toCombinatorialMap.faceSucc d, ?_, ?_⟩
    · rw [hq.isOuter_iff]
      apply (hq.outer_cycle.succ_mem)
      rcases List.mem_append.mp hdm with h1 | h1 <;> simp [outerList, h1]
    · rw [FaceShape.vtx_phi, ht'' d hd, ht' v hv]

theorem IsFinal.leftLen_eq (h : M.IsFinal) : leftLen M.B = M.UL.length := by
  have hq := h.1
  have hnd : (M.UL ++ M.LR.reverse.map M.B.edgeInv).Nodup := by
    have := hq.outer_cycle.2.1
    rwa [h.outerList_eq] at this
  have hUL : M.UL.Nodup := (List.nodup_append.mp hnd).1
  unfold leftLen
  have : Nat.card {e : Fin N // M.B.IsOuter e ∧ ¬ M.B.missing e ∧ M.B.tail e} =
      Nat.card {e : Fin N // e ∈ M.UL.toFinset} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro e
    rw [hq.isOuter_iff, h.outerList_eq]
    simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_toFinset]
    constructor
    · rintro ⟨h1 | ⟨f, hf, rfl⟩, -, h3⟩
      · exact h1
      · exact absurd (hq.fwd f (by simp [hf])) ((FaceShape.tail_edgeInv hq.noMissing f).mp h3)
    · intro h1
      exact ⟨Or.inl h1, hq.noMissing e, hq.fwd e (by simp [h1])⟩
  rw [this, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hUL]

theorem IsFinal.rightLen_eq (h : M.IsFinal) : rightLen M.B = M.LR.length := by
  have hq := h.1
  have hnd : (M.UL ++ M.LR.reverse.map M.B.edgeInv).Nodup := by
    have := hq.outer_cycle.2.1
    rwa [h.outerList_eq] at this
  have hLR : (M.LR.reverse.map M.B.edgeInv).Nodup := (List.nodup_append.mp hnd).2.1
  unfold rightLen
  have : Nat.card {e : Fin N // M.B.IsOuter e ∧ ¬ M.B.missing e ∧ ¬ M.B.tail e} =
      Nat.card {e : Fin N // e ∈ (M.LR.reverse.map M.B.edgeInv).toFinset} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro e
    rw [hq.isOuter_iff, h.outerList_eq]
    simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_toFinset]
    constructor
    · rintro ⟨h1 | h1, -, h3⟩
      · exact absurd (hq.fwd e (by simp [h1])) h3
      · exact h1
    · intro h1
      refine ⟨Or.inr h1, hq.noMissing e, ?_⟩
      obtain ⟨f, hf, rfl⟩ := h1
      rw [FaceShape.tail_edgeInv hq.noMissing]
      exact not_not.mpr (hq.fwd f (by simp [hf]))
  rw [this, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hLR]
  simp

end QMap

end BipolarBusemann

end
