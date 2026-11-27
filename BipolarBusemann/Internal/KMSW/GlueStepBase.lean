module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QKMap
public import BipolarBusemann.Internal.KMSW.QIsQMain
public import BipolarBusemann.Internal.KMSW.KMapStep
public import BipolarBusemann.Internal.KMSW.Glue
public import BipolarBusemann.Internal.KMSW.QIso
public import BipolarBusemann.Internal.KMSW.GlueChain
public import BipolarBusemann.Internal.KMSW.GluePhi

/-!
# The step relation `kmapQ (s.step t) ≅ glue (kmapQ s) t`: common tools (packet K4b, deliverable 4)

The dart bijection `dsplit : Fin (2 * a') ≃ Fin (2 * a) ⊕ Fin (2 * n)` (`a' = a + n`), and the reduction of
`phi_comm` to `CycChain` statements along the cycles of the new state.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

/-- `Fin (2 * a') ≃ Fin (2 * a) ⊕ Fin (2 * n)` for `a' = a + n`: the first `2a` darts are the old ones. -/
def dsplit {a n a' : ℕ} (h : a' = a + n) : Fin (2 * a') ≃ Fin (2 * a) ⊕ Fin (2 * n) where
  toFun d := if hd : d.1 < 2 * a then Sum.inl ⟨d.1, hd⟩
    else Sum.inr ⟨d.1 - 2 * a, by have := d.2; omega⟩
  invFun := Sum.elim (fun i => ⟨i.1, by have := i.2; omega⟩)
    (fun j => ⟨2 * a + j.1, by have := j.2; omega⟩)
  left_inv d := by
    by_cases hd : d.1 < 2 * a
    · simp [hd]
    · simp only [hd, dite_false, Sum.elim_inr]; apply Fin.ext; simp; omega
  right_inv x := by
    rcases x with i | j
    · simp [i.2]
    · have : ¬ (2 * a + j.1 < 2 * a) := by omega
      simp [this]

theorem dsplit_lt {a n a' : ℕ} (h : a' = a + n) (d : Fin (2 * a')) (hd : d.1 < 2 * a) :
    dsplit h d = Sum.inl ⟨d.1, hd⟩ := by simp [dsplit, hd]

theorem dsplit_ge {a n a' : ℕ} (h : a' = a + n) (d : Fin (2 * a')) (hd : ¬ d.1 < 2 * a) :
    dsplit h d = Sum.inr ⟨d.1 - 2 * a, by have := d.2; omega⟩ := by simp [dsplit, hd]

theorem dsplit_symm_inl {a n a' : ℕ} (h : a' = a + n) (i : Fin (2 * a)) :
    ((dsplit h).symm (Sum.inl i)).1 = i.1 := rfl

theorem dsplit_symm_inr {a n a' : ℕ} (h : a' = a + n) (j : Fin (2 * n)) :
    ((dsplit h).symm (Sum.inr j)).1 = 2 * a + j.1 := rfl

namespace KState

variable {s : KState}

/-- If a permutation moves along the (image of the) cycles of `s`, the bijection `e` intertwines it with
the face permutation. -/
theorem phi_comm_of_chains (h : Good s) {X : Type*} (π : Equiv.Perm X)
    (e : Fin (2 * s.E.length) ≃ X)
    (hcl : ∀ l ∈ s.cycles, QMap.CycChain π (l.map (fun x => e (dartOf h x))))
    (d : Fin (2 * s.E.length)) : e (phiOf h d) = π (e d) := by
  obtain ⟨l, hl, hd⟩ := CycPart.exists_cyc h.perm d.2
  have hnd : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  have hln : l.Nodup := (List.nodup_flatten.mp hnd).1 l hl
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hd
  have := (hcl l hl).getElem i (by simpa using hi)
  simp only [List.getElem_map, List.length_map] at this
  have hb : (i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have e1 : (phiOf h d).1 = l[(i + 1) % l.length]'hb := by
    rw [phiOf, CycPart.phiPerm_val h.perm hl d hd, ← hix, CycPart.nxt_getElem hln hi]
  have e2 : dartOf h l[i] = d := Fin.ext (by rw [dartOf_val h (by have := d.2; omega), hix])
  have e3 : dartOf h l[(i + 1) % l.length] = phiOf h d :=
    Fin.ext (by rw [dartOf_val h (by have := (phiOf h d).2; omega), e1])
  rw [e2, e3] at this
  exact this.symm

/-- Each cycle of a good state is a cycle of the face permutation (as a list of `Fin` darts). -/
theorem cycChain_phi (h : Good s) {l : List ℕ} (hl : l ∈ s.cycles) :
    QMap.CycChain (phiOf h) (l.map (dartOf h)) := by
  have hnd : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  have hln : l.Nodup := (List.nodup_flatten.mp hnd).1 l hl
  have hlt : ∀ x ∈ l, x < 2 * s.E.length := fun x hx => CycPart.lt_of_cyc h.perm hl hx
  have hne : l ≠ [] := h.cycles_ne l hl
  apply QMap.cycChain_of_getElem
  intro i hi
  simp only [List.length_map] at hi
  have hb : (i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  simp only [List.getElem_map, List.length_map]
  apply Fin.ext
  have hmem : l[i] ∈ l := List.getElem_mem hi
  have hlti : l[i] < 2 * s.E.length := hlt _ hmem
  have : (phiOf h (dartOf h l[i])).1 = CycPart.nxt l l[i] := by
    have := CycPart.phiPerm_val h.perm hl (dartOf h l[i]) (by rw [dartOf_val h hlti]; exact hmem)
    rw [dartOf_val h hlti] at this
    exact this
  rw [this, CycPart.nxt_getElem hln hi, dartOf_val h (hlt _ (List.getElem_mem hb))]

section dartOf

variable {s' : KState}

theorem dsplit_dartOf_old (h : Good s) (h' : Good s') {n : ℕ} (hn : s'.E.length = s.E.length + n)
    {x : ℕ} (hx : x < 2 * s.E.length) :
    dsplit hn (dartOf h' x) = Sum.inl (dartOf h x) := by
  have hx' : x < 2 * s'.E.length := by omega
  have h1 : (dartOf h' x).1 = x := dartOf_val h' hx'
  have h2 : (dartOf h' x).1 < 2 * s.E.length := by omega
  rw [dsplit_lt hn _ h2]
  apply congrArg
  apply Fin.ext
  rw [dartOf_val h hx, h1]

theorem dsplit_dartOf_new (h' : Good s') {n : ℕ} (hn : s'.E.length = s.E.length + n)
    {x : ℕ} (hx : 2 * s.E.length ≤ x) (hx' : x < 2 * s'.E.length) :
    dsplit hn (dartOf h' x) = Sum.inr ⟨x - 2 * s.E.length, by omega⟩ := by
  have h1 : (dartOf h' x).1 = x := dartOf_val h' hx'
  have h2 : ¬ (dartOf h' x).1 < 2 * s.E.length := by omega
  rw [dsplit_ge hn _ h2]
  apply congrArg
  apply Fin.ext
  simp [h1]

theorem edgeInv_dartOf_fwd (h : Good s) {e : ℕ} (he : e < s.E.length) :
    (kmapQ s h).B.toCombinatorialMap.edgeInv (dartOf h (2 * e)) = dartOf h (2 * e + 1) := by
  apply Fin.ext
  rw [kmapQ_edgeInv, dartOf_val h (by omega), dartOf_val h (by omega), xor1_even]

theorem map_g_fwd (h : Good s) (h' : Good s') {n : ℕ} (hn : s'.E.length = s.E.length + n)
    {l : List ℕ} (hl : ∀ e ∈ l, e < s.E.length) :
    (l.map (fun e => 2 * e)).map (fun x => dsplit hn (dartOf h' x)) =
      (fwdList h l).map Sum.inl := by
  unfold fwdList
  simp only [List.map_map]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply]
  exact dsplit_dartOf_old h h' hn (by have := hl e he; omega)

theorem map_g_bwd (h : Good s) (h' : Good s') {n : ℕ} (hn : s'.E.length = s.E.length + n)
    {l : List ℕ} (hl : ∀ e ∈ l, e < s.E.length) :
    (l.map (fun e => 2 * e + 1)).map (fun x => dsplit hn (dartOf h' x)) =
      ((fwdList h l).map (kmapQ s h).B.toCombinatorialMap.edgeInv).map Sum.inl := by
  unfold fwdList
  simp only [List.map_map]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply]
  rw [edgeInv_dartOf_fwd h (hl e he)]
  exact dsplit_dartOf_old h h' hn (by have := hl e he; omega)

end dartOf

theorem kmapQ_glueHyp (h : Good s) : QMap.GlueHyp (kmapQ s h) := by
  refine ⟨isCycleList_outer h, ?_, ?_⟩
  · have := h.inv.wf.ne
    simp only [kmapQ_UL, fwdList, ne_eq, List.map_eq_nil_iff]
    exact this
  · have := h.inv.lrne
    simp only [kmapQ_LR, fwdList, ne_eq, List.map_eq_nil_iff]
    exact this

/-- The darts of an old face cycle are not on the external cycle. -/
theorem face_not_outer (h : Good s) {l : List ℕ} (hl : l ∈ s.faces.map faceCycle) :
    ∀ x ∈ l, x ∉ s.outerCycle := by
  have h1 : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  simp only [cycles, List.flatten_cons] at h1
  have := (List.nodup_append.mp h1).2.2
  intro x hx hx'
  exact this x hx' x (List.mem_flatten.mpr ⟨l, hl, hx⟩) rfl

theorem face_not_outerList (h : Good s) {l : List ℕ} (hl : l ∈ s.faces.map faceCycle) :
    ∀ b ∈ l.map (dartOf h), b ∉ (kmapQ s h).outerList := by
  intro b hb hb'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  have hlt : x < 2 * s.E.length := CycPart.lt_of_cyc h.perm (List.mem_cons_of_mem _ hl) hx
  have hv := outerList_val h
  have : (dartOf h x).1 ∈ s.outerCycle := by
    rw [← hv]; exact List.mem_map.mpr ⟨_, hb', rfl⟩
  rw [dartOf_val h hlt] at this
  exact face_not_outer h hl x hx this

theorem cycChain_faceSucc (h : Good s) {l : List ℕ} (hl : l ∈ s.cycles) :
    QMap.CycChain (kmapQ s h).B.toCombinatorialMap.faceSucc (l.map (dartOf h)) := by
  rw [kmapQ_toCM, kmapCM_faceSucc]
  exact cycChain_phi h hl

theorem kmapQ_noMissing (h : Good s) : ∀ d, ¬ (kmapQ s h).B.missing d := fun _ hd => hd

/-- Building the isomorphism `kmapQ s' ≅ glue (kmapQ s) t` from the compatibility of the missing flags, the four
lists and the cycles. -/
theorem exists_qiso {s' : KState} (h : Good s) (h' : Good s') (t : Step)
    (hn : s'.E.length = s.E.length + QMap.glueN (kmapQ s h) t)
    (hmiss : ∀ d : Fin (2 * s'.E.length), (kmapQ s' h').miss d ↔
      QMap.glueMiss (kmapQ s h) t (dsplit hn d))
    (hUL : QMap.glueUL (kmapQ s h) t = (kmapQ s' h').UL.map (dsplit hn))
    (hUR : QMap.glueUR (kmapQ s h) t = (kmapQ s' h').UR.map (dsplit hn))
    (hLR : QMap.glueLR (kmapQ s h) t = (kmapQ s' h').LR.map (dsplit hn))
    (hLL : QMap.glueLL (kmapQ s h) t = (kmapQ s' h').LL.map (dsplit hn))
    (hcl : ∀ l ∈ s'.cycles, QMap.CycChain (QMap.gluePhi (kmapQ s h) t)
      (l.map (fun x => dsplit hn (dartOf h' x)))) :
    Nonempty (QMap.QIso (kmapQ s' h') (QMap.glue (kmapQ s h) (kmapQ_noMissing h) t)) := by
  refine ⟨{
    e := dsplit hn
    edgeInv_comm := ?_
    phi_comm := ?_
    tail_iff := ?_
    miss_iff := ?_
    UL_eq := hUL
    UR_eq := hUR
    LR_eq := hLR
    LL_eq := hLL }⟩
  · intro d
    show dsplit hn ((kmapQ s' h').B.toCombinatorialMap.edgeInv d) =
      QMap.glueAlpha (kmapQ s h) t (dsplit hn d)
    have hv := kmapQ_edgeInv h' d
    by_cases hd : d.1 < 2 * s.E.length
    · have hd' : ((kmapQ s' h').B.toCombinatorialMap.edgeInv d).1 < 2 * s.E.length := by
        rw [hv]; exact xor1_lt hd
      rw [dsplit_lt hn _ hd', dsplit_lt hn _ hd]
      simp only [QMap.glueAlpha, Equiv.sumCongr_apply, Sum.map_inl]
      congr 1
    · have hd' : ¬ ((kmapQ s' h').B.toCombinatorialMap.edgeInv d).1 < 2 * s.E.length := by
        rw [hv]
        rcases Nat.even_or_odd' d.1 with ⟨k, hk | hk⟩
        · rw [hk, xor1_even]; omega
        · rw [hk, xor1_odd]; omega
      rw [dsplit_ge hn _ hd', dsplit_ge hn _ hd]
      simp only [QMap.glueAlpha, Equiv.sumCongr_apply, Sum.map_inr]
      congr 1
      apply Fin.ext
      simp only [alphaPerm_val]
      rw [hv]
      rcases Nat.even_or_odd' d.1 with ⟨k, hk | hk⟩
      · have hk' : d.1 - 2 * s.E.length = 2 * (k - s.E.length) := by omega
        rw [hk', xor1_even, hk, xor1_even]; omega
      · have hk' : d.1 - 2 * s.E.length = 2 * (k - s.E.length) + 1 := by omega
        rw [hk', xor1_odd, hk, xor1_odd]; omega
  · intro d
    have := phi_comm_of_chains h' _ (dsplit hn) hcl d
    show dsplit hn ((kmapQ s' h').B.toCombinatorialMap.faceSucc d) =
      (QMap.glueCM (kmapQ s h) t).faceSucc (dsplit hn d)
    rw [QMap.glueCM_faceSucc, kmapQ_toCM, kmapCM_faceSucc]
    exact this
  · intro d
    show QMap.glueTail (kmapQ s h) t (dsplit hn d) ↔ (kmapQ s' h').B.tail d
    by_cases hd : d.1 < 2 * s.E.length
    · rw [dsplit_lt hn d hd]; rfl
    · rw [dsplit_ge hn d hd]
      simp only [QMap.glueTail, Sum.elim_inr]
      show _ % 2 = 0 ↔ d.1 % 2 = 0
      omega
  · intro d
    exact (hmiss d).symm

end KState

end BipolarBusemann

end
