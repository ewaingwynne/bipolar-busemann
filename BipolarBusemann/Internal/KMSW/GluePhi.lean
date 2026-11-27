module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QMap
public import BipolarBusemann.Internal.KMSW.Glue
public import BipolarBusemann.Internal.KMSW.GlueSplice

/-!
# The face permutation of `glue` along the new lists (packet K4b, deliverable 2)

For a marked map `M` satisfying `IsQ`, the face permutation of `glue M hM t` moves along the new external
cycle and the new face cycle, and along every old face cycle disjoint from the external cycle of `M`
(`glue_outer_cycChain`, `glue_face_cycChain`, `glue_other_cycChain`).  This is the splice lemma
`splice_face` / `splice_pendant` applied to the cycle `ρ` of `glue`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

theorem mem_newF {n : ℕ} (y : Fin (2 * n)) : y ∈ newF n ↔ y.1 % 2 = 0 := by
  unfold newF
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩; simp
  · intro h
    refine ⟨⟨y.1 / 2, by have := y.2; omega⟩, Fin.ext ?_⟩
    simp; omega

theorem mem_newB {n : ℕ} (y : Fin (2 * n)) : y ∈ newB n ↔ y.1 % 2 = 1 := by
  unfold newB
  simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩; simp
  · intro h
    refine ⟨⟨y.1 / 2, by have := y.2; omega⟩, Fin.ext ?_⟩
    simp; omega

theorem newF_nodup (n : ℕ) : (newF n).Nodup := by
  unfold newF
  refine (List.nodup_finRange n).map_on ?_
  intro a _ b _ h
  have := congrArg Fin.val h
  simp only at this
  exact Fin.ext (by omega)

theorem newB_nodup (n : ℕ) : (newB n).Nodup := by
  unfold newB
  refine (List.nodup_reverse.mpr (List.nodup_finRange n)).map_on ?_
  intro a _ b _ h
  have := congrArg Fin.val h
  simp only at this
  exact Fin.ext (by omega)

theorem newF_length (n : ℕ) : (newF n).length = n := by simp [newF]
theorem newB_length (n : ℕ) : (newB n).length = n := by simp [newB]

theorem newF_ne_nil {n : ℕ} (h : n ≠ 0) : newF n ≠ [] := by
  intro h'; have := newF_length n; rw [h'] at this; simp at this; omega

theorem newB_ne_nil {n : ℕ} (h : n ≠ 0) : newB n ≠ [] := by
  intro h'; have := newB_length n; rw [h'] at this; simp at this; omega

/-- The three properties of a marked map used by the surgery `glue`: the external cycle is a `φ`-cycle, and
`UL`, `LR` are non-empty. -/
structure GlueHyp {D : Type*} [Fintype D] [DecidableEq D] (M : QMap D) : Prop where
  outer_cycle : IsCycleList M.B.toCombinatorialMap.faceSucc M.outerList
  ul_ne : M.UL ≠ []
  lr_ne : M.LR ≠ []

theorem IsQ.glueHyp {D : Type*} [Fintype D] [DecidableEq D] {M : QMap D} (h : M.IsQ) :
    M.GlueHyp := ⟨h.outer_cycle, h.ul_ne, h.lr_ne⟩

section generic

variable {D Y : Type*}

theorem ell_nodup {c q : D} {F B : List Y} (hcq : c ≠ q) (hF : F.Nodup) (hB : B.Nodup)
    (hFB : ∀ y ∈ F, ∀ z ∈ B, y ≠ z) :
    ([Sum.inl c] ++ F.map Sum.inr ++ [Sum.inl q] ++ B.map Sum.inr).Nodup := by
  have e : ([Sum.inl c] ++ F.map Sum.inr ++ [Sum.inl q] ++ B.map Sum.inr : List (D ⊕ Y)) =
      Sum.inl c :: (F.map Sum.inr ++ Sum.inl q :: B.map Sum.inr) := by simp
  rw [e, List.nodup_cons, List.nodup_append, List.nodup_cons]
  refine ⟨by simpa using hcq, hF.map Sum.inr_injective, ⟨by simp, hB.map Sum.inr_injective⟩, ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_cons] at ha hb
  obtain ⟨y, hy, rfl⟩ := ha
  rcases hb with rfl | ⟨z, hz, rfl⟩
  · simp
  · intro h
    exact hFB y hy z hz (Sum.inr_injective h)

end generic

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem glueRho_face {M : QMap D} {x y : ℕ} {a c : D} (ha : M.UL.getLast? = some a)
    (hc : (M.UL.drop (M.UL.length - (x + 1))).head? = some c) :
    glueRho M (.face x y) = List.formPerm ([Sum.inl c] ++
      (newF (glueN M (.face x y))).map Sum.inr ++ [Sum.inl (M.B.toCombinatorialMap.faceSucc a)] ++
      (newB (glueN M (.face x y))).map Sum.inr) := by
  dsimp only [glueRho]
  rw [ha, hc]

theorem glueRho_east_b {M : QMap D} {a : D} (ha : M.UL.getLast? = some a) (hU : M.UR = []) :
    glueRho M .east = List.formPerm ([Sum.inl (M.B.toCombinatorialMap.faceSucc a)] ++
      (newF (glueN M .east)).map Sum.inr ++ (newB (glueN M .east)).map Sum.inr) := by
  unfold glueRho
  rw [ha]
  simp [hU]

theorem glueRho_east_a {M : QMap D} (hU : M.UR ≠ []) : glueRho M .east = 1 := by
  unfold glueRho
  rcases M.UL.getLast? with _ | a
  · rfl
  · simp [hU]

theorem glueN_east_b {M : QMap D} (hU : M.UR = []) : glueN M .east = 1 := by simp [glueN, hU]
theorem glueN_east_a {M : QMap D} (hU : M.UR ≠ []) : glueN M .east = 0 := by simp [glueN, hU]

/-- The old external cycle, cut at the face: `UL = P ++ C`, `S` the rest. -/
theorem outerList_split (M : QMap D) (j : ℕ) :
    M.outerList = M.UL.take j ++ M.UL.drop j ++
      (M.UR ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv ++
        M.LL.reverse.map M.B.toCombinatorialMap.edgeInv) := by
  conv_lhs => unfold outerList; rw [← List.take_append_drop j M.UL]
  simp [List.append_assoc]

theorem glue_face_cycChains {M : QMap D} (h : M.GlueHyp) {x y : ℕ}
    (hx : x + 1 ≤ M.UL.length) :
    CycChain (gluePhi M (.face x y))
      ((M.UL.take (M.UL.length - (x + 1))).map Sum.inl ++
        (newF (glueN M (.face x y))).map Sum.inr ++
        (M.UR ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv ++
          M.LL.reverse.map M.B.toCombinatorialMap.edgeInv).map Sum.inl) ∧
    CycChain (gluePhi M (.face x y))
      ((M.UL.drop (M.UL.length - (x + 1))).map Sum.inl ++
        (newB (glueN M (.face x y))).map Sum.inr) := by
  obtain ⟨hne, hnd, hchain⟩ := isCycleList_iff.mp h.outer_cycle
  set j := M.UL.length - (x + 1) with hj
  have hL := outerList_split M j
  set P := M.UL.take j with hP
  set C := M.UL.drop j with hC
  set S := M.UR ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv ++
        M.LL.reverse.map M.B.toCombinatorialMap.edgeInv with hS
  have hUL : M.UL = P ++ C := (List.take_append_drop j M.UL).symm
  have hCl : C.length = x + 1 := by simp only [hC, List.length_drop, hj]; omega
  have hCne : C ≠ [] := by intro h0; rw [h0] at hCl; simp at hCl
  obtain ⟨c, hc⟩ : ∃ c, C.head? = some c := by
    cases hC' : C with
    | nil => exact absurd hC' hCne
    | cons c l => exact ⟨c, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, C.getLast? = some a := by
    cases hC' : C.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hC') hCne
    | some a => exact ⟨a, rfl⟩
  have hSne : S ≠ [] := by
    have hl : 0 < M.LR.length := List.length_pos_iff.mpr h.lr_ne
    intro h0
    have := congrArg List.length h0
    simp only [hS, List.length_append, List.length_map, List.length_reverse,
      List.length_nil] at this
    omega
  obtain ⟨q, hq⟩ : ∃ q, S.head? = some q := by
    cases hS' : S with
    | nil => exact absurd hS' hSne
    | cons q l => exact ⟨q, rfl⟩
  rw [hL] at hnd hchain
  have hjCS : M.B.toCombinatorialMap.faceSucc a = q := by
    have := hchain.1.infix (l₁ := C ++ S) ⟨P, [], by simp⟩
    exact (List.isChain_append.mp this).2.2 a ha q hq
  have hULlast : M.UL.getLast? = some a := by
    rw [hUL, List.getLast?_append_of_ne_nil _ hCne]; exact ha
  have hρ := glueRho_face (x := x) (y := y) hULlast hc
  rw [hjCS] at hρ
  have hnd1 := List.nodup_append.mp hnd
  have hcq : c ≠ q := hnd1.2.2 c (List.mem_append_right _ (List.mem_of_mem_head? hc)) q
    (List.mem_of_mem_head? hq)
  have hFB : ∀ y' ∈ newF (glueN M (.face x y)), ∀ z ∈ newB (glueN M (.face x y)), y' ≠ z := by
    intro y' hy' z hz h0
    rw [mem_newF] at hy'; rw [mem_newB] at hz; rw [h0] at hy'; omega
  have hell := ell_nodup (c := c) (q := q) hcq (newF_nodup _) (newB_nodup _) hFB
  have hnF : newF (glueN M (.face x y)) ≠ [] := newF_ne_nil (by simp [glueN])
  have hnB : newB (glueN M (.face x y)) ≠ [] := newB_ne_nil (by simp [glueN])
  have hlen : 2 ≤ ([Sum.inl c] ++ (newF (glueN M (.face x y))).map Sum.inr ++ [Sum.inl q] ++
      (newB (glueN M (.face x y))).map Sum.inr : List (D ⊕ Fin (2 * glueN M (.face x y)))).length := by
    obtain ⟨f0, F0, hF0⟩ := List.exists_cons_of_ne_nil hnF
    rw [hF0]; simp
  have hcyc := formPerm_cycChain hell hlen
  have hfix : ∀ z, z ∉ ([Sum.inl c] ++ (newF (glueN M (.face x y))).map Sum.inr ++ [Sum.inl q] ++
      (newB (glueN M (.face x y))).map Sum.inr) →
      List.formPerm ([Sum.inl c] ++ (newF (glueN M (.face x y))).map Sum.inr ++ [Sum.inl q] ++
      (newB (glueN M (.face x y))).map Sum.inr) z = z := fun z hz => List.formPerm_apply_of_notMem hz
  have := splice_face hc hq hnF hnB hnd hchain hcyc hfix
  unfold gluePhi
  rw [hρ]
  exact this

theorem getLast_ul {M : QMap D} (h : M.GlueHyp) : ∃ a, M.UL.getLast? = some a := by
  cases hl : M.UL.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h.ul_ne
  | some a => exact ⟨a, rfl⟩

theorem mem_outerList_of_mem_UL {M : QMap D} {d : D} (hd : d ∈ M.UL) : d ∈ M.outerList := by
  simp [outerList, hd]

/-- `glueRho M t` fixes the old darts that are not on the old external cycle. -/
theorem glueRho_fix_inl {M : QMap D} (h : M.GlueHyp) {t : Step} (ht : M.Adm t) {b : D}
    (hb : b ∉ M.outerList) : glueRho M t (Sum.inl b) = Sum.inl b := by
  obtain ⟨a, ha⟩ := getLast_ul h
  have haUL : a ∈ M.UL := List.mem_of_getLast? ha
  have hqo : M.B.toCombinatorialMap.faceSucc a ∈ M.outerList :=
    h.outer_cycle.succ_mem (mem_outerList_of_mem_UL haUL)
  cases t with
  | east =>
    by_cases hU : M.UR = []
    · rw [glueRho_east_b ha hU]
      apply List.formPerm_apply_of_notMem
      simp only [List.mem_append, List.mem_singleton, List.mem_map, reduceCtorEq, and_false,
        exists_false, or_false, Sum.inl.injEq]
      rintro rfl
      exact hb hqo
    · rw [glueRho_east_a hU]; rfl
  | face x y =>
    have hx : x + 1 ≤ M.UL.length := ht
    obtain ⟨c, hc⟩ : ∃ c, (M.UL.drop (M.UL.length - (x + 1))).head? = some c := by
      cases hh : (M.UL.drop (M.UL.length - (x + 1))).head? with
      | none =>
        rw [List.head?_eq_none_iff] at hh
        have := congrArg List.length hh
        simp only [List.length_drop, List.length_nil] at this
        omega
      | some c => exact ⟨c, rfl⟩
    have hcUL : c ∈ M.UL := List.mem_of_mem_drop (List.mem_of_mem_head? hc)
    rw [glueRho_face ha hc]
    apply List.formPerm_apply_of_notMem
    simp only [List.mem_append, List.mem_singleton, List.mem_map, reduceCtorEq, and_false,
      exists_false, or_false, Sum.inl.injEq]
    rintro ((rfl | rfl))
    · exact hb (mem_outerList_of_mem_UL hcUL)
    · exact hb hqo

theorem glue_east_a_cycChain {M : QMap D} (hU : M.UR ≠ []) {l : List D}
    (hl : CycChain M.B.toCombinatorialMap.faceSucc l) :
    CycChain (gluePhi M .east) (l.map Sum.inl) := by
  have : gluePhi M .east = glueRho M .east * Equiv.sumCongr M.B.toCombinatorialMap.faceSucc
    (Equiv.refl _) := rfl
  rw [this]
  exact splice_other hl (fun b _ => by rw [glueRho_east_a hU]; rfl)

theorem glue_east_b_cycChain {M : QMap D} (h : M.GlueHyp) (hU : M.UR = []) :
    CycChain (gluePhi M .east)
      (M.UL.map Sum.inl ++
        ((newF (glueN M .east)) ++ (newB (glueN M .east))).map Sum.inr ++
        (M.LR.reverse.map M.B.toCombinatorialMap.edgeInv ++
          M.LL.reverse.map M.B.toCombinatorialMap.edgeInv).map Sum.inl) := by
  obtain ⟨hne, hnd, hchain⟩ := isCycleList_iff.mp h.outer_cycle
  obtain ⟨a, ha⟩ := getLast_ul h
  have hL : M.outerList = M.UL ++ (M.LR.reverse.map M.B.toCombinatorialMap.edgeInv ++
        M.LL.reverse.map M.B.toCombinatorialMap.edgeInv) := by
    simp [outerList, hU]
  set S := M.LR.reverse.map M.B.toCombinatorialMap.edgeInv ++
        M.LL.reverse.map M.B.toCombinatorialMap.edgeInv with hS
  have hSne : S ≠ [] := by
    have hl : 0 < M.LR.length := List.length_pos_iff.mpr h.lr_ne
    intro h0
    have := congrArg List.length h0
    simp only [hS, List.length_append, List.length_map, List.length_reverse,
      List.length_nil] at this
    omega
  obtain ⟨q, hq⟩ : ∃ q, S.head? = some q := by
    cases hS' : S with
    | nil => exact absurd hS' hSne
    | cons q l => exact ⟨q, rfl⟩
  rw [hL] at hnd hchain
  have hjUS : M.B.toCombinatorialMap.faceSucc a = q :=
    (List.isChain_append.mp hchain.1).2.2 a ha q hq
  have hρ := glueRho_east_b ha hU
  rw [hjUS] at hρ
  have hFB : ∀ y' ∈ newF (glueN M .east), ∀ z ∈ newB (glueN M .east), y' ≠ z := by
    intro y' hy' z hz h0
    rw [mem_newF] at hy'; rw [mem_newB] at hz; rw [h0] at hy'; omega
  have hn1 : glueN M .east ≠ 0 := by rw [glueN_east_b hU]; omega
  have hW : newF (glueN M .east) ++ newB (glueN M .east) ≠ [] := by
    intro h0; exact newF_ne_nil hn1 (List.append_eq_nil_iff.mp h0).1
  have hell : ([Sum.inl q] ++ (newF (glueN M .east) ++ newB (glueN M .east)).map Sum.inr :
      List (D ⊕ Fin (2 * glueN M .east))).Nodup := by
    rw [List.nodup_append]
    refine ⟨by simp, ?_, by simp⟩
    refine List.Nodup.map Sum.inr_injective ?_
    rw [List.nodup_append]
    exact ⟨newF_nodup _, newB_nodup _, hFB⟩
  have hρ' : glueRho M .east = List.formPerm ([Sum.inl q] ++
      (newF (glueN M .east) ++ newB (glueN M .east)).map Sum.inr) := by
    rw [hρ]; simp
  have hlen : 2 ≤ ([Sum.inl q] ++ (newF (glueN M .east) ++ newB (glueN M .east)).map Sum.inr :
      List (D ⊕ Fin (2 * glueN M .east))).length := by
    have := newF_length (glueN M .east)
    have := newB_length (glueN M .east)
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have hcyc := formPerm_cycChain hell hlen
  have hfix : ∀ z, z ∉ ([Sum.inl q] ++ (newF (glueN M .east) ++ newB (glueN M .east)).map Sum.inr) →
      glueRho M .east z = z := fun z hz => by rw [hρ']; exact List.formPerm_apply_of_notMem hz
  have := splice_pendant hq h.ul_ne hW hnd hchain (hρ' ▸ hcyc) hfix
  unfold gluePhi
  exact this

theorem glue_other_cycChain {M : QMap D} (h : M.GlueHyp) {t : Step} (ht : M.Adm t) {l : List D}
    (hl : CycChain M.B.toCombinatorialMap.faceSucc l) (hdis : ∀ b ∈ l, b ∉ M.outerList) :
    CycChain (gluePhi M t) (l.map Sum.inl) := by
  have : gluePhi M t = glueRho M t * Equiv.sumCongr M.B.toCombinatorialMap.faceSucc
    (Equiv.refl _) := rfl
  rw [this]
  exact splice_other hl (fun b hb => glueRho_fix_inl h ht (hdis b hb))

end QMap

end BipolarBusemann

end
