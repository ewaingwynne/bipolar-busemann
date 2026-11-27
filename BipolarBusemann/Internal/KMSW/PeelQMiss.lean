module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQBasic
public import BipolarBusemann.Internal.KMSW.PeelQGen

/-!
# The case `missingize` of `peel_isQ` (packet K5b, part 2)

If the active edge `l` is neither pendant nor starts a face (`φ l ≠ α l`, `φ (α l)` backward), the peeled map
has the same completed map `B`: only the lists and the missing set change (`UL := UL.dropLast`,
`UR := l :: UR`, `miss := miss ∪ {l, α l}`).  `missN M l` is this marked map; `missN_isQ` shows that it is in `Q`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

/-- The marked map obtained by making the active edge `l` missing. -/
def missN (M : QMap D) (l : D) : QMap D where
  B := M.B
  miss := fun d => M.miss d ∨ d = l ∨ d = M.B.toCombinatorialMap.edgeInv l
  UL := M.UL.dropLast
  UR := l :: M.UR
  LR := M.LR
  LL := M.LL

theorem peelCaseAt_eq_missingize_iff (M : QMap D) (l : D) :
    peelCaseAt M l = .missingize ↔
      M.B.toCombinatorialMap.faceSucc l ≠ M.B.toCombinatorialMap.edgeInv l ∧
        ¬ M.B.tail (M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l)) := by
  unfold peelCaseAt
  split_ifs with h1 h2 <;> simp [h1, *]

theorem planAt_missingize {l : D} (hc : peelCaseAt M l = .missingize) :
    planAt M l = ⟨.east, [], fun d => M.miss d ∨ d = l ∨ d = M.B.toCombinatorialMap.edgeInv l,
      M.UL.dropLast, l :: M.UR, M.LR, M.LL⟩ := by
  unfold planAt; rw [hc]

theorem missN_isQ (h : M.IsQ) (hLL : M.LL = []) {U : List D} {l : D} (hUL : M.UL = U ++ [l])
    (hnp : M.B.toCombinatorialMap.faceSucc l ≠ M.B.toCombinatorialMap.edgeInv l)
    (hnf : ¬ M.B.tail (M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l))) :
    (missN M l).IsQ := by
  have hU := h.U_ne_nil_of_not_face hUL hnf
  obtain ⟨U'', a, rfl⟩ : ∃ U'' a, U = U'' ++ [a] := by
    rcases List.eq_nil_or_concat U with h0 | ⟨U'', a, h0⟩
    · exact absurd h0 hU
    · exact ⟨U'', a, by simpa using h0⟩
  have hUL2 : M.UL = U'' ++ [a, l] := by rw [hUL]; simp
  have hlLR := h.not_mem_LR_of_not_pendant hLL hUL hnp
  have hlUR : l ∉ M.UR ++ M.LL := fun hm => (h.disj.2 l hm).1 (by simp [hUL])
  have hdrop : M.UL.dropLast = U'' ++ [a] := by rw [hUL2]; simp
  have hlist : M.UL.dropLast ++ (l :: M.UR) = M.UL ++ M.UR := by rw [hUL2]; simp
  have hlnU : l ∉ U'' ++ [a] := by
    have := h.UL_nodup
    rw [hUL] at this
    exact fun hm => (List.nodup_append.mp this).2.2 l hm l (by simp) rfl
  have hrot : ¬ M.B.tail (M.B.toCombinatorialMap.rot l) := by
    rw [h.rot_UL_last hUL2, h.tail_edgeInv_iff]
    exact not_not.mpr (h.fwd a (by simp [hUL2]))
  have hout : ∀ e, M.B.tail e → dartTailVertex M.B e = dartTailVertex M.B l → e = l := by
    intro e he hev
    by_contra hne
    apply hnf
    rw [FaceShape.tail_phi_edgeInv_iff (fsHyp_of_isQ h) (h.fwd l (by simp [hUL])) hrot]
    exact ⟨e, hne, (FaceShape.vtx_eq_iff _ _ _).mp hev.symm, he⟩
  have houter : (missN M l).outerList = M.outerList := by
    simp only [outerList, missN, hdrop]
    rw [hUL2]; simp
  refine ⟨h.noMissing, h.planar, h.acyclic, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hu', hs⟩ := h.source
    refine ⟨u, hu, hu', fun d hd => hs d ?_⟩
    simp only [missN, hdrop] at hd
    cases U'' with
    | nil => simpa [hUL2] using hd
    | cons b U3 => simpa [hUL2] using hd
  · obtain ⟨t, ht, ht', hs⟩ := h.sink
    refine ⟨t, ht, ht', fun d hd => hs d ?_⟩
    have : (missN M l).UL ++ (missN M l).UR = M.UL ++ M.UR := hlist
    rwa [this] at hd
  · intro d hd
    simp only [missN, hdrop, List.mem_append, List.mem_cons] at hd
    apply h.fwd
    rw [hUL2]; simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil]
    tauto
  · simp [missN, hdrop]
  · exact h.lr_ne
  · show IsCycleList _ (missN M l).outerList
    rw [houter]; exact h.outer_cycle
  · show (missN M l).B.outer ∈ (missN M l).outerList
    rw [houter]; exact h.outer_mem
  · have hd := h.disj
    refine ⟨?_, ?_⟩
    · simp only [missN, List.cons_append]
      exact List.nodup_cons.mpr ⟨hlUR, hd.1⟩
    · intro d hd'
      have hd'' : d = l ∨ d ∈ M.UR ++ M.LL := by simpa [missN] using hd'
      rcases hd'' with rfl | hm
      · exact ⟨by show d ∉ M.UL.dropLast; rw [hdrop]; exact hlnU, hlLR⟩
      · have := hd.2 d hm
        exact ⟨fun hm' => this.1 (List.mem_of_mem_dropLast hm'), this.2⟩
  · intro d
    simp only [missN]
    rw [h.miss_iff d]
    simp only [List.mem_cons]
    have hα := M.B.toCombinatorialMap.edgeInv_invol
    have hiff : d = M.B.toCombinatorialMap.edgeInv l ↔ M.B.toCombinatorialMap.edgeInv d = l :=
      ⟨fun h => by rw [h, hα], fun h => by rw [← h, hα]⟩
    rw [hiff]
    tauto
  · intro d hd e he hev
    simp only [missN, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hout e he hev
    · exact h.p3_ur d hd e he hev
  · intro d hd e he hev
    exact h.p3_ll d hd e he hev

theorem rem_missingize {l : D} (hc : peelCaseAt M l = .missingize) (d : D) :
    ¬ (planAt M l).rem M d := by
  rw [planAt_missingize hc]; simp [Plan.rem]

theorem psi_missingize (h : M.IsQ) {l : D} (hUL : M.UL.getLast? = some l)
    (hc : peelCaseAt M l = .missingize) (d : D) :
    (planAt M l).psi M d = M.B.toCombinatorialMap.faceSucc d := by
  have hno : (planAt M l).newOuter M = M.outerList := by
    rw [planAt_missingize hc]
    obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp hUL
    simp only [Plan.newOuter, outerList]
    rw [hU]; simp
  unfold Plan.psi
  rw [hno]
  by_cases hd : d ∈ M.outerList
  · rw [if_pos hd]; exact formPerm_apply_of_cycle h.outer_cycle hd
  · rw [if_neg hd]

theorem ok_missingize (h : M.IsQ) {l : D} (hUL : M.UL.getLast? = some l)
    (hc : peelCaseAt M l = .missingize) : (planAt M l).OK M := by
  refine ⟨h.noMissing, ⟨l, rem_missingize hc l⟩, fun d _ => rem_missingize hc _, ?_⟩
  intro a _ b _ hab
  rw [psi_missingize h hUL hc, psi_missingize h hUL hc] at hab
  exact M.B.toCombinatorialMap.faceSucc.injective hab

/-- **Case `missingize` of `peel`**: the peeled map is isomorphic to `missN M l`, and it is standard. -/
theorem peel_missingize (h : M.IsQ) (hLL : M.LL = []) {l : D} (hUL : M.UL.getLast? = some l)
    (hc : peelCaseAt M l = .missingize) :
    ∃ hOK : (planAt M l).OK M, (planAt M l).step = .east ∧ (Plan.mkMap hOK).IsStd ∧
      Nonempty (QIso (Plan.mkMap hOK) (missN M l)) := by
  have hOK := ok_missingize h hUL hc
  obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp hUL
  have hcc := (peelCaseAt_eq_missingize_iff M l).mp hc
  have hUne := h.U_ne_nil_of_not_face hU hcc.2
  refine ⟨hOK, by rw [planAt_missingize hc], ?_, ⟨?_⟩⟩
  · apply Plan.mkMap_isStd hOK
    · rw [planAt_missingize hc, hU]; simpa using hUne
    · intro d _; exact rem_missingize hc d
  · have := Plan.mkMapIsoNil hOK (rem_missingize hc) (psi_missingize h hUL hc)
    have hN : (⟨M.B, (planAt M l).miss', (planAt M l).UL', (planAt M l).UR', (planAt M l).LR',
        (planAt M l).LL'⟩ : QMap D) = missN M l := by
      rw [planAt_missingize hc]; rfl
    exact hN ▸ this

end QMap

end BipolarBusemann

end
