module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QIso
public import BipolarBusemann.Internal.KMSW.GlueFinal

/-!
# Rigidity of final marked maps (packet K67)

A final marked map (`IsFinal`: bipolar, `UR = LL = []`) is determined by its completed map: the external
`faceSucc`-cycle is `UL ++ (reverse LR).map edgeInv`, a forward run followed by a backward run, so `UL` and
`LR` are recovered from the unique external dart `y` with `tail y ∧ ¬ tail (φ⁻¹ y)` and the two run
lengths (`IsFinal.shape`).  Consequently a bijection of darts commuting with `edgeInv`, `faceSucc`, `tail`
and the external face is a `QIso` of final marked maps (`qiso_of_final`).  This is the point `(G2)` of the
design: `DIso` compares faces, `QIso` compares lists.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] {N N' : ℕ}

theorem IsFinal.not_miss {M : QMap D} (h : M.IsFinal) (d : D) : ¬ M.miss d := by
  have := h.1.miss_iff d
  rw [h.2.1, h.2.2] at this
  simpa using this

theorem IsCycleList.getElem_eq {φ : Equiv.Perm D} {l : List D} (h : IsCycleList φ l) (i : ℕ)
    (hi : i < l.length) : l[i] = φ^[i] (l[0]'(by omega)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := h.2.2 i (by omega)
    simp only [Nat.mod_eq_of_lt hi] at h1
    rw [← h1, ih (by omega), Function.iterate_succ_apply']

theorem IsCycleList.symm_head {φ : Equiv.Perm D} {l : List D} (h : IsCycleList φ l)
    (h0 : 0 < l.length) :
    φ.symm (l[0]) = l[l.length - 1]'(by omega) := by
  rw [Equiv.symm_apply_eq]
  have h1 := h.2.2 (l.length - 1) (by omega)
  have : (l.length - 1 + 1) % l.length = 0 := by
    rw [Nat.sub_add_cancel h0]; exact Nat.mod_self _
  simpa [this] using h1.symm



theorem IsFinal.outerList_eq' {M : QMap D} (h : M.IsFinal) :
    M.outerList = M.UL ++ M.LR.reverse.map M.B.edgeInv := by
  obtain ⟨-, hUR, hLL⟩ := h
  simp [outerList, hUR, hLL]

theorem IsFinal.length_outerList {M : QMap D} (h : M.IsFinal) :
    M.outerList.length = M.UL.length + M.LR.length := by
  rw [h.outerList_eq']; simp

theorem IsFinal.getElem_outerList_UL {M : QMap D} (h : M.IsFinal) {i : ℕ} (hi : i < M.UL.length)
    (hl : i < M.outerList.length) : M.outerList[i] = M.UL[i] := by
  simp [h.outerList_eq', List.getElem_append_left hi]

theorem IsFinal.getElem_outerList_LR {M : QMap D} (h : M.IsFinal) {j : ℕ} (hj : j < M.LR.length)
    (hl : M.UL.length + j < M.outerList.length) :
    M.outerList[M.UL.length + j] = M.B.toCombinatorialMap.edgeInv (M.LR.reverse[j]'(by simpa using hj)) := by
  simp [h.outerList_eq', List.getElem_append_right]

theorem IsFinal.tail_getElem {M : QMap (Fin N)} (h : M.IsFinal) {i : ℕ} (hi : i < M.outerList.length) :
    M.B.tail (M.outerList[i]) ↔ i < M.UL.length := by
  have hlen := h.length_outerList
  by_cases hia : i < M.UL.length
  · rw [h.getElem_outerList_UL hia hi]
    exact ⟨fun _ => hia, fun _ => h.1.fwd _ (by simp)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = M.UL.length + k := ⟨i - M.UL.length, by omega⟩
    have hj : k < M.LR.length := by omega
    have := h.getElem_outerList_LR hj hi
    rw [this, FaceShape.tail_edgeInv h.1.noMissing]
    have hf := h.1.fwd (M.LR.reverse[k]'(by simpa using hj))
      (by simp [List.getElem_mem])
    exact ⟨fun h' => absurd hf h', fun h' => absurd h' hia⟩

/-- **Rigidity of a final marked map.**  `UL` and `LR` are recovered from the starting dart `y` of the forward
run of the external face (the unique external dart with `tail y` and `¬ tail (φ⁻¹ y)`) and the run lengths. -/
theorem IsFinal.shape {M : QMap (Fin N)} (h : M.IsFinal) :
    ∃ y : Fin N, M.B.IsOuter y ∧ M.B.tail y ∧ ¬ M.B.tail ((M.B.toCombinatorialMap.faceSucc).symm y) ∧
      (∀ y' : Fin N, M.B.IsOuter y' → M.B.tail y' →
        ¬ M.B.tail ((M.B.toCombinatorialMap.faceSucc).symm y') → y' = y) ∧
      M.UL = (List.range M.UL.length).map (fun i => (M.B.toCombinatorialMap.faceSucc)^[i] y) ∧
      M.LR.reverse = (List.range M.LR.length).map
        (fun j => M.B.toCombinatorialMap.edgeInv ((M.B.toCombinatorialMap.faceSucc)^[M.UL.length + j] y)) := by
  have hq := h.1
  have hlen := h.length_outerList
  have hapos : 0 < M.UL.length := List.length_pos_iff.mpr hq.ul_ne
  have hcpos : 0 < M.LR.length := List.length_pos_iff.mpr hq.lr_ne
  have hl0 : 0 < M.outerList.length := by omega
  set y := M.outerList[0] with hy
  have hcyc := hq.outer_cycle
  have hget : ∀ i (hi : i < M.outerList.length), M.outerList[i] = (M.B.toCombinatorialMap.faceSucc)^[i] y :=
    fun i hi => hcyc.getElem_eq i hi
  have hyo : M.B.IsOuter y := (hq.isOuter_iff y).mpr (List.getElem_mem _)
  have hyt : M.B.tail y := (h.tail_getElem hl0).mpr hapos
  have hyn : ¬ M.B.tail ((M.B.toCombinatorialMap.faceSucc).symm y) := by
    rw [hcyc.symm_head hl0]
    rw [h.tail_getElem (by omega)]
    omega
  refine ⟨y, hyo, hyt, hyn, ?_, ?_, ?_⟩
  · intro y' ho ht hn
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hq.isOuter_iff y').mp ho)
    rw [h.tail_getElem hi] at ht
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rfl
    · exfalso
      apply hn
      have h1 := hcyc.2.2 (i - 1) (by omega)
      have h2 : (i - 1 + 1) % M.outerList.length = i := by
        rw [Nat.sub_add_cancel hpos]; exact Nat.mod_eq_of_lt hi
      simp only [h2] at h1
      have : (M.B.toCombinatorialMap.faceSucc).symm (M.outerList[i]) = M.outerList[i - 1]'(by omega) := by
        rw [Equiv.symm_apply_eq]; exact h1.symm
      rw [this, h.tail_getElem (by omega)]
      omega
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [← h.getElem_outerList_UL (by simpa using h1) (by omega)]
      exact hget i (by omega)
  · apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have h3 : j < M.LR.length := by simpa using h1
      have := h.getElem_outerList_LR h3 (by omega)
      have e1 : (M.B.toCombinatorialMap.faceSucc)^[M.UL.length + j] y =
          M.B.toCombinatorialMap.edgeInv (M.LR.reverse[j]'(by simpa using h3)) :=
        (hget _ (by omega)).symm.trans this
      rw [e1, M.B.toCombinatorialMap.edgeInv_invol]

theorem iterate_comm_equiv {α β : Type*} (e : α ≃ β) (f : Equiv.Perm α) (g : Equiv.Perm β)
    (hfg : ∀ x, e (f x) = g (e x)) (k : ℕ) (x : α) : e (f^[k] x) = g^[k] (e x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hfg]

/-- **A bijection of the darts of two final marked maps that commutes with `edgeInv`, `faceSucc` and `tail`
and respects the external face is a `QIso`** (the lists are determined by the external face). -/
theorem qiso_of_final {M : QMap (Fin N)} {M' : QMap (Fin N')} (h : M.IsFinal) (h' : M'.IsFinal)
    (e : Fin N ≃ Fin N')
    (hα : ∀ d, e (M.B.toCombinatorialMap.edgeInv d) = M'.B.toCombinatorialMap.edgeInv (e d))
    (hφ : ∀ d, e (M.B.toCombinatorialMap.faceSucc d) = M'.B.toCombinatorialMap.faceSucc (e d))
    (ht : ∀ d, M'.B.tail (e d) ↔ M.B.tail d)
    (ho : ∀ d, M.B.IsOuter d ↔ M'.B.IsOuter (e d)) : Nonempty (QIso M M') := by
  obtain ⟨y, hyo, hyt, hyn, huniq, hUL, hLR⟩ := h.shape
  obtain ⟨y', hyo', hyt', hyn', huniq', hUL', hLR'⟩ := h'.shape
  have hey : e y = y' := by
    apply huniq'
    · exact (ho y).mp hyo
    · exact (ht y).mpr hyt
    · intro hc
      apply hyn
      have : (M'.B.toCombinatorialMap.faceSucc).symm (e y) = e ((M.B.toCombinatorialMap.faceSucc).symm y) := by
        rw [Equiv.symm_apply_eq, ← hφ, Equiv.apply_symm_apply]
      rw [this] at hc
      exact (ht _).mp hc
  have hlen : M.UL.length = M'.UL.length := by
    rw [← h.leftLen_eq, ← h'.leftLen_eq]
    unfold leftLen
    apply Nat.card_congr
    exact Equiv.subtypeEquiv e (fun d => ⟨fun ⟨a, _, c⟩ => ⟨(ho d).mp a, h'.1.noMissing _, (ht d).mpr c⟩,
      fun ⟨a, _, c⟩ => ⟨(ho d).mpr a, h.1.noMissing _, (ht d).mp c⟩⟩)
  have hlen' : M.LR.length = M'.LR.length := by
    rw [← h.rightLen_eq, ← h'.rightLen_eq]
    unfold rightLen
    apply Nat.card_congr
    exact Equiv.subtypeEquiv e (fun d => ⟨fun ⟨a, _, c⟩ => ⟨(ho d).mp a, h'.1.noMissing _, fun hc => c ((ht d).mp hc)⟩,
      fun ⟨a, _, c⟩ => ⟨(ho d).mpr a, h.1.noMissing _, fun hc => c ((ht d).mpr hc)⟩⟩)
  have hit := iterate_comm_equiv e _ _ hφ
  refine ⟨{ e := e
            edgeInv_comm := hα
            phi_comm := hφ
            tail_iff := ht
            miss_iff := ?_
            UL_eq := ?_
            UR_eq := ?_
            LR_eq := ?_
            LL_eq := ?_ }⟩
  · intro d
    exact ⟨fun hm => absurd hm (h'.not_miss _), fun hm => absurd hm (h.not_miss _)⟩
  · rw [hUL', List.map_congr_left (fun a _ => rfl), hUL, List.map_map, ← hlen]
    apply List.map_congr_left
    intro i _
    simp [hit, hey]
  · rw [h.2.1, h'.2.1]; rfl
  · have : M'.LR.reverse = M.LR.reverse.map e := by
      rw [hLR', hLR, List.map_map, ← hlen, ← hlen']
      apply List.map_congr_left
      intro j _
      simp [hit, hey, hα]
    have h2 := congrArg List.reverse this
    rw [List.reverse_reverse, ← List.map_reverse, List.reverse_reverse] at h2
    exact h2
  · rw [h.2.2, h'.2.2]; rfl

end QMap

end BipolarBusemann

end
