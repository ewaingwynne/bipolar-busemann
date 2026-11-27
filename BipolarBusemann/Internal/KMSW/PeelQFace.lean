module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQOrbit
public import BipolarBusemann.Internal.KMSW.PeelQMiss

/-!
# The case `face` of `peel` (packet K5b, part 6): the runs of the face cycle of `α l`

For `IsQ M` and `l` forward with `φ (α l)` forward, the cycle of `α l` is `fwd ++ bwd ++ [α l]` with `fwd` a nonempty
run of forward darts and `bwd` a run of backward darts (the face-shape lemma), and `faceRuns M l = (fwd, bwd)`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

theorem takeWhile_eq_take_of {X : Type*} {p : X → Bool} : ∀ (a : ℕ) (l : List X), a ≤ l.length →
    (∀ i (hi : i < l.length), i < a → p l[i] = true) →
    (∀ i (hi : i < l.length), a ≤ i → p l[i] = false) →
    l.takeWhile p = l.take a ∧ l.dropWhile p = l.drop a := by
  intro a
  induction a with
  | zero =>
    intro l _ _ h2
    cases l with
    | nil => simp
    | cons x l =>
      have := h2 0 (by simp) (Nat.zero_le _)
      simp only [List.getElem_cons_zero] at this
      simp [this]
  | succ a ih =>
    intro l ha h1 h2
    cases l with
    | nil => simp at ha
    | cons x l =>
      have hx := h1 0 (by simp) (by omega)
      simp only [List.getElem_cons_zero] at hx
      have := ih l (by simpa using ha)
        (fun i hi hia => by
          have := h1 (i + 1) (by simpa using hi) (by omega)
          simpa only [List.getElem_cons_succ] using this)
        (fun i hi hia => by
          have := h2 (i + 1) (by simpa using hi) (by omega)
          simpa only [List.getElem_cons_succ] using this)
      simp [hx, this.1, this.2]

/-- The runs of the face cycle of `α l`. -/
theorem IsQ.face_runs (h : M.IsQ) {l : D} (hl : M.B.tail l)
    (hφ : M.B.tail (M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l))) :
    ∃ fwd bwd : List D, faceRuns M l = (fwd, bwd) ∧ fwd ≠ [] ∧ (∀ d ∈ fwd, M.B.tail d) ∧
      (∀ d ∈ bwd, ¬ M.B.tail d) ∧
      IsCycleList M.B.toCombinatorialMap.faceSucc (fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l]) := by
  classical
  set φ := M.B.toCombinatorialMap.faceSucc with hφdef
  set x := M.B.toCombinatorialMap.edgeInv l with hx
  obtain ⟨a, c, hsh, hlast, -, -⟩ := FaceShape.edgeInv_face_shape (fsHyp_of_isQ h) hl hφ
  rw [← hφdef, ← hx] at hsh hlast
  set y := φ x with hy
  set Fl := orbitList φ y with hFl
  have hcyc := orbitList_isCycleList φ y
  have hlen : Fl.length = a + c := by rw [hFl, orbitList_length, hsh.2.2.1]
  have hlastF : Fl.getLast? = some x := by
    rw [hFl, orbitList_last]
    simp [hy]
  have hdl : Fl = Fl.dropLast ++ [x] := by
    rw [List.dropLast_append_getLast?]; exact hlastF
  have hft : faceTail φ x = Fl.dropLast := faceTail_eq_dropLast hcyc hlastF
  set tl := Fl.dropLast with htl
  have hc := hsh.2.1
  have ha := hsh.1
  have hlen' : tl.length = a + c - 1 := by rw [htl, List.length_dropLast, hlen]
  have hget : ∀ i (hi : i < tl.length), tl[i] = φ^[i] y := by
    intro i hi
    have := List.getElem_dropLast (xs := Fl) (i := i) (by simpa [htl] using hi)
    refine this.trans ?_
    exact orbitList_getElem φ y i (by have h1 := hlen; have h2 := hlen'; show i < Fl.length; omega)
  have hrun := takeWhile_eq_take_of (p := fun d => decide (M.B.tail d)) a tl (by omega)
    (fun i hi hia => by simpa [hget i hi] using hsh.2.2.2.1 i hia)
    (fun i hi hia => by
      have := hsh.2.2.2.2 (i - a) (by omega)
      rw [show a + (i - a) = i by omega] at this
      simpa [hget i hi] using this)
  have hfr : faceRuns M l = (tl.take a, tl.drop a) := by
    simp only [faceRuns, ← hφdef, ← hx, hft]
    rw [hrun.1, hrun.2]
  refine ⟨tl.take a, tl.drop a, hfr, ?_, ?_, ?_, ?_⟩
  · intro h0
    have : (tl.take a).length = 0 := by rw [h0]; rfl
    rw [List.length_take] at this
    omega
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    simp only [List.length_take, List.getElem_take] at hi ⊢
    rw [hget i (by omega)]
    exact hsh.2.2.2.1 i (by omega)
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    simp only [List.length_drop, List.getElem_drop] at hi ⊢
    rw [hget _ (by omega)]
    have := hsh.2.2.2.2 i (by omega)
    exact this
  · rw [List.take_append_drop]
    rw [← hdl]; exact hcyc

/-- The backward run of a face is the reversed image under `α` of the path above `z` (induction along the run). -/
theorem IsQ.back_run (h : M.IsQ) :
    ∀ (B : List D) (x z : D) (W : List D),
    (∀ d ∈ B, ¬ M.B.tail d) →
    List.IsChain (fun a b => M.B.toCombinatorialMap.faceSucc a = b) (B ++ [x]) →
    x = M.B.toCombinatorialMap.edgeInv z →
    List.IsChain (fun a b => dartHeadVertex M.B a = dartTailVertex M.B b) (z :: W) →
    (∀ w ∈ W, ∀ e, M.B.tail e → dartTailVertex M.B e = dartTailVertex M.B w → e = w) →
    (∀ z' ∈ (z :: W).getLast?, ∀ e, M.B.tail e → dartTailVertex M.B e ≠ dartHeadVertex M.B z') →
    B.length ≤ W.length ∧ B.reverse = (W.take B.length).map M.B.toCombinatorialMap.edgeInv := by
  intro B
  induction B using List.reverseRecOn with
  | nil => intro x z W _ _ _ _ _ _; simp
  | append_singleton B1 b ih =>
    intro x z W hb hch hx hpath hp3 hend
    have hbb : ¬ M.B.tail b := hb b (by simp)
    have hφb : M.B.toCombinatorialMap.faceSucc b = x := by
      have := hch.infix (l₁ := [b, x]) ⟨B1, [], by simp⟩
      simpa using this
    have hch1 : List.IsChain (fun a b => M.B.toCombinatorialMap.faceSucc a = b) (B1 ++ [b]) :=
      hch.left_of_append (l₂ := [x]) |> fun hh => by simpa using hh
    have he : M.B.tail (M.B.toCombinatorialMap.edgeInv b) := by
      have := (h.tail_edgeInv_iff b)
      by_contra hn
      exact hbb (by by_contra hb'; exact hn (this.mpr hb'))
    have hv : dartTailVertex M.B (M.B.toCombinatorialMap.edgeInv b) = dartHeadVertex M.B z := by
      have e1 : dartTailVertex M.B (M.B.toCombinatorialMap.edgeInv b) = dartHeadVertex M.B b := rfl
      rw [e1, ← FaceShape.vtx_phi, hφb, hx]; rfl
    cases W with
    | nil =>
      exfalso
      exact hend z (by simp) _ he hv
    | cons w W' =>
      have hzw : dartHeadVertex M.B z = dartTailVertex M.B w := by
        have := hpath.infix (l₁ := [z, w]) ⟨[], W', by simp⟩
        simpa using this
      have hew : M.B.toCombinatorialMap.edgeInv b = w :=
        hp3 w (by simp) _ he (hv.trans hzw)
      have hbw : b = M.B.toCombinatorialMap.edgeInv w := by rw [← hew, M.B.toCombinatorialMap.edgeInv_invol]
      have hpath' : List.IsChain (fun a b => dartHeadVertex M.B a = dartTailVertex M.B b) (w :: W') :=
        hpath.right_of_append (l₁ := [z]) |> fun hh => by simpa using hh
      have hend' : ∀ z' ∈ (w :: W').getLast?, ∀ e, M.B.tail e →
          dartTailVertex M.B e ≠ dartHeadVertex M.B z' := by
        intro z' hz'
        apply hend z'
        simpa [List.getLast?_cons_cons] using hz'
      obtain ⟨h1, h2⟩ := ih b w W' (fun d hd => hb d (by simp [hd])) hch1 hbw hpath'
        (fun w' hw' => hp3 w' (by simp [hw'])) hend'
      refine ⟨by simp; omega, ?_⟩
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.length_append,
        List.length_singleton, List.take_succ_cons, List.map_cons]
      rw [h2, hbw]

theorem peelCaseAt_eq_face_iff (M : QMap D) (l : D) :
    peelCaseAt M l = .face ↔
      M.B.toCombinatorialMap.faceSucc l ≠ M.B.toCombinatorialMap.edgeInv l ∧
        M.B.tail (M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l)) := by
  unfold peelCaseAt
  split_ifs with h1 h2 <;> simp [h1, *]

/-- The data of the face case: runs `fwd`, `bwd` of the face of `α l`, with the left run given by `UR`. -/
theorem IsQ.face_data (h : M.IsQ) (hLL : M.LL = []) {U : List D} {l : D} (hUL : M.UL = U ++ [l])
    (hnp : M.B.toCombinatorialMap.faceSucc l ≠ M.B.toCombinatorialMap.edgeInv l)
    (hφ : M.B.tail (M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l))) :
    ∃ fwd bwd : List D, faceRuns M l = (fwd, bwd) ∧ fwd ≠ [] ∧ (∀ d ∈ fwd, M.B.tail d) ∧
      (∀ d ∈ bwd, ¬ M.B.tail d) ∧
      IsCycleList M.B.toCombinatorialMap.faceSucc (fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l]) ∧
      bwd.length ≤ M.UR.length ∧
      bwd.reverse = (M.UR.take bwd.length).map M.B.toCombinatorialMap.edgeInv := by
  have hfl : M.B.tail l := h.fwd l (by simp [hUL])
  obtain ⟨fwd, bwd, hr, hne, hf, hb, hC⟩ := h.face_runs hfl hφ
  refine ⟨fwd, bwd, hr, hne, hf, hb, hC, ?_⟩
  obtain ⟨t, ht, -, hsink⟩ := h.sink
  have hch : List.IsChain (fun a b => M.B.toCombinatorialMap.faceSucc a = b) (bwd ++ [M.B.toCombinatorialMap.edgeInv l]) :=
    (by have := hC.isChain; rw [List.append_assoc] at this; exact this.right_of_append (l₁ := fwd))
  have hup := h.chain_upper
  rw [hUL, List.append_assoc] at hup
  have hup' := hup.right_of_append (l₁ := U)
  simp only [List.singleton_append] at hup'
  obtain ⟨h1, h2⟩ := h.back_run bwd _ l M.UR hb hch rfl hup'
    (fun w hw e he hev => h.p3_ur w hw e he hev) (by
      intro z' hz' e he hev
      have hz'' : (M.UL ++ M.UR).getLast? = some z' := by
        have : (M.UL ++ M.UR).getLast? = (l :: M.UR).getLast? := by
          rw [hUL, List.append_assoc]
          cases hUR : M.UR with
          | nil => simp
          | cons u R =>
            rw [List.singleton_append, List.getLast?_append_of_ne_nil _ (by simp)]
        rw [this]; exact hz'
      exact h.not_tail_of_sink ht he (hev.trans (hsink z' hz'')))
  exact ⟨h1, h2⟩

theorem planAt_face {l : D} (hc : peelCaseAt M l = .face) :
    planAt M l = ⟨.face ((faceRuns M l).1.length - 1) (faceRuns M l).2.length,
      l :: M.UR.take (faceRuns M l).2.length, M.miss, M.UL.dropLast ++ (faceRuns M l).1,
      M.UR.drop (faceRuns M l).2.length, M.LR, M.LL⟩ := by
  unfold planAt; rw [hc]

theorem IsQ.edgeInv_not_mem_outer (h : M.IsQ) (hLL : M.LL = []) {U : List D} {l : D}
    (hUL : M.UL = U ++ [l])
    (hnp : M.B.toCombinatorialMap.faceSucc l ≠ M.B.toCombinatorialMap.edgeInv l) :
    M.B.toCombinatorialMap.edgeInv l ∉ M.outerList := by
  intro hm
  have hfl : M.B.tail l := h.fwd l (by simp [hUL])
  have hnt : ¬ M.B.tail (M.B.toCombinatorialMap.edgeInv l) := fun hh => (h.tail_edgeInv_iff l).mp hh hfl
  simp only [outerList, hLL, List.mem_append, List.mem_map, List.mem_reverse, List.reverse_nil,
    List.map_nil, List.not_mem_nil, or_false] at hm
  rcases hm with (hm | hm) | ⟨q, hq, hqe⟩
  · exact hnt (h.fwd _ (by simp [hm]))
  · exact hnt (h.fwd _ (by simp [hm]))
  · have : q = l := M.B.toCombinatorialMap.edgeInv.injective hqe
    exact h.not_mem_LR_of_not_pendant hLL hUL hnp (this ▸ hq)

theorem face_cover (h : M.IsQ) (hLL : M.LL = []) {l : D} (hUL : M.UL.getLast? = some l)
    (hc : peelCaseAt M l = .face) :
    ∃ L : List D, L.Nodup ∧ (∀ d, M.B.toCombinatorialMap.faceSucc d ∈ L ↔ d ∈ L) ∧
      L.Perm ((planAt M l).newOuter M ++ ((planAt M l).remE ++
        (planAt M l).remE.map M.B.toCombinatorialMap.edgeInv)) ∧ (planAt M l).newOuter M ≠ [] := by
  obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp hUL
  obtain ⟨hnp, hφ⟩ := (peelCaseAt_eq_face_iff M l).mp hc
  obtain ⟨fwd, bwd, hr, hne, hf, hb, hC, hlen, hrev⟩ := h.face_data hLL hU hnp hφ
  have hx := h.edgeInv_not_mem_outer hLL hU hnp
  have hdis : ∀ d, d ∈ M.outerList → d ∉ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l] := by
    intro d hd hdC
    have hxC : M.B.toCombinatorialMap.edgeInv l ∈ fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l] := by simp
    have := hC.sameCycle hxC hdC
    exact hx (h.outer_cycle.mem_of_sameCycle hd this.symm)
  have hnd : (M.outerList ++ (fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l])).Nodup :=
    List.nodup_append.mpr ⟨h.outerList_nodup, hC.2.1, fun a ha b hb' hab => hdis a ha (hab ▸ hb')⟩
  have hinv : ∀ d, M.B.toCombinatorialMap.faceSucc d ∈ M.outerList ++ (fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l]) ↔
      d ∈ M.outerList ++ (fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l]) := by
    intro d
    constructor
    · intro hd
      rcases List.mem_append.mp hd with hd | hd
      · exact List.mem_append.mpr (Or.inl (h.outer_cycle.mem_of_succ_mem hd))
      · exact List.mem_append.mpr (Or.inr (hC.mem_of_succ_mem hd))
    · intro hd
      rcases List.mem_append.mp hd with hd | hd
      · exact List.mem_append.mpr (Or.inl (h.outer_cycle.succ_mem hd))
      · exact List.mem_append.mpr (Or.inr (hC.succ_mem hd))
  have hplan := planAt_face (M := M) hc
  rw [hr] at hplan
  simp only at hplan
  have hno : (planAt M l).newOuter M = ((U ++ fwd) ++ M.UR.drop bwd.length) ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv := by
    rw [hplan]; simp [Plan.newOuter, hU, hLL]
  refine ⟨_, hnd, hinv, ?_, ?_⟩
  · rw [hno, hplan, List.perm_iff_count]
    intro z
    have hcnt := congrArg (List.count z) hrev
    rw [List.count_reverse] at hcnt
    have hUR := List.take_append_drop bwd.length M.UR
    have e1 : M.outerList = U ++ [l] ++ (M.UR.take bwd.length ++ M.UR.drop bwd.length) ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv := by
      simp [outerList, hU, hLL, hUR]
    rw [e1]
    simp only [List.count_append, List.count_reverse, List.count_cons, List.count_nil, List.map_cons,
      List.map_nil, List.count_singleton']
    omega
  · rw [hno]; simp [hne]

theorem ok_face (h : M.IsQ) (hLL : M.LL = []) {l : D} (hUL : M.UL.getLast? = some l)
    (hc : peelCaseAt M l = .face) : (planAt M l).OK M := by
  obtain ⟨L, hnd, hinv, hperm, hne⟩ := face_cover h hLL hUL hc
  exact Plan.ok_of_cover h.noMissing L hnd hinv hperm hne

theorem face_not_rem (h : M.IsQ) (hLL : M.LL = []) {l : D} (hUL : M.UL.getLast? = some l)
    (hc : peelCaseAt M l = .face) : ∀ d ∈ (planAt M l).newOuter M, ¬ (planAt M l).rem M d := by
  obtain ⟨L, hnd, hinv, hperm, hne⟩ := face_cover h hLL hUL hc
  exact Plan.disj_of_cover L hnd hperm

end QMap

end BipolarBusemann

end
