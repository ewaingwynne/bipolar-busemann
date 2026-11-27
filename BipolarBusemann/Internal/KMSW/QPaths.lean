module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QMap

/-!
# The boundary paths of a `Q`-map are directed paths from the source to the sink (packet K4a)

In `IsQ` the two boundary paths are not separate hypotheses: they are read off the external `faceSucc`-cycle
`UL ++ UR ++ (reverse LR)⁻¹ ++ (reverse LL)⁻¹`.  We record the consequences: `UL ++ UR` and `LL ++ LR`
are chains of darts (the head vertex of each is the tail vertex of the next), the two paths start at
the same vertex (the source `u`, by `IsQ.source`) and end at the same vertex (the sink, by `IsQ.sink`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : QMap D}

theorem IsCycleList.isChain {φ : Equiv.Perm D} {l : List D} (hc : IsCycleList φ l) :
    List.IsChain (fun a b => φ a = b) l := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have := hc.2.2 i (by omega)
  simpa [Nat.mod_eq_of_lt hi] using this

theorem IsCycleList.wrap {φ : Equiv.Perm D} {l : List D} (hc : IsCycleList φ l) {a z : D}
    (ha : l.head? = some a) (hz : l.getLast? = some z) : φ z = a := by
  have hne := hc.1
  have hlen : 0 < l.length := List.length_pos_iff.mpr hne
  have h1 := hc.2.2 (l.length - 1) (by omega)
  simp only [Nat.sub_add_cancel hlen, Nat.mod_self] at h1
  have hz' : l[l.length - 1] = z := by
    rw [List.getLast?_eq_getElem?] at hz
    simpa [List.getElem?_eq_getElem (show l.length - 1 < l.length by omega)] using hz
  have ha' : l[0] = a := by
    rw [List.head?_eq_getElem?] at ha
    simpa [List.getElem?_eq_getElem hlen] using ha
  rw [← hz', h1, ha']

theorem outerList_eq (M : QMap D) :
    M.outerList = (M.UL ++ M.UR) ++ ((M.LL ++ M.LR).reverse.map M.B.toCombinatorialMap.edgeInv) := by
  simp [QMap.outerList, List.reverse_append, List.map_append, List.append_assoc]

theorem vtx_phi' (B : DirectedMapWithMissing D) (x : D) :
    dartTailVertex B (B.toCombinatorialMap.faceSucc x) = dartHeadVertex B x := by
  unfold dartTailVertex dartHeadVertex CombinatorialMap.faceSucc
  exact Quotient.sound ⟨1, by simp⟩

theorem IsQ.chain_upper (hQ : M.IsQ) :
    List.IsChain (fun a b => dartHeadVertex M.B a = dartTailVertex M.B b) (M.UL ++ M.UR) := by
  have hc := hQ.outer_cycle.isChain
  rw [outerList_eq, List.isChain_append] at hc
  refine hc.1.imp ?_
  intro a b hab
  rw [← vtx_phi', hab]

theorem IsQ.chain_lower (hQ : M.IsQ) :
    List.IsChain (fun a b => dartHeadVertex M.B a = dartTailVertex M.B b) (M.LL ++ M.LR) := by
  have hc := hQ.outer_cycle.isChain
  rw [outerList_eq, List.isChain_append] at hc
  have h2 : List.IsChain (fun a b => M.B.toCombinatorialMap.faceSucc a = b)
      ((((M.LL ++ M.LR).map M.B.toCombinatorialMap.edgeInv)).reverse) := by
    simpa [List.map_reverse] using hc.2.1
  have h3 := (List.isChain_map M.B.toCombinatorialMap.edgeInv).mp (List.isChain_reverse.mp h2)
  refine h3.imp ?_
  intro a b hab
  have e1 : dartHeadVertex M.B a = dartTailVertex M.B (M.B.toCombinatorialMap.edgeInv a) := rfl
  have e2 : dartHeadVertex M.B (M.B.toCombinatorialMap.edgeInv b) = dartTailVertex M.B b := by
    unfold dartHeadVertex; rw [M.B.toCombinatorialMap.edgeInv_invol]; rfl
  rw [e1, ← hab, vtx_phi', e2]

theorem IsQ.lower_start (hQ : M.IsQ) {d d' : D} (hd : (M.LL ++ M.LR).head? = some d)
    (hd' : M.UL.head? = some d') : dartTailVertex M.B d = dartTailVertex M.B d' := by
  have hc := hQ.outer_cycle
  have hhead : M.outerList.head? = some d' := by
    rw [outerList_eq]
    cases hUL : M.UL with
    | nil => simp [hUL] at hd'
    | cons a l => simp [hUL] at hd'; simp [hd']
  have hlast : M.outerList.getLast? = some (M.B.toCombinatorialMap.edgeInv d) := by
    rw [outerList_eq]
    obtain ⟨c, l, hl⟩ : ∃ c l, M.LL ++ M.LR = c :: l := by
      cases h : M.LL ++ M.LR with
      | nil => simp [h] at hd
      | cons c l => exact ⟨c, l, rfl⟩
    rw [hl] at hd ⊢
    have hdc : c = d := by simpa using hd
    subst hdc
    simp [List.getLast?_append]
  have := hc.wrap hhead hlast
  have e : dartTailVertex M.B d' = dartHeadVertex M.B (M.B.toCombinatorialMap.edgeInv d) := by
    rw [← this, vtx_phi']
  rw [e]
  unfold dartHeadVertex; rw [M.B.toCombinatorialMap.edgeInv_invol]; rfl

theorem IsQ.lower_end (hQ : M.IsQ) {d d' : D} (hd : (M.LL ++ M.LR).getLast? = some d)
    (hd' : (M.UL ++ M.UR).getLast? = some d') : dartHeadVertex M.B d = dartHeadVertex M.B d' := by
  have hc := hQ.outer_cycle.isChain
  rw [outerList_eq, List.isChain_append] at hc
  have hq : ((M.LL ++ M.LR).reverse.map M.B.toCombinatorialMap.edgeInv).head? =
      some (M.B.toCombinatorialMap.edgeInv d) := by
    rw [List.head?_map, List.head?_reverse, hd]; rfl
  have hjunc := hc.2.2 d' hd' _ hq
  have e1 : dartHeadVertex M.B d = dartTailVertex M.B (M.B.toCombinatorialMap.edgeInv d) := rfl
  rw [e1, ← hjunc, vtx_phi']

end QMap

end BipolarBusemann

end
