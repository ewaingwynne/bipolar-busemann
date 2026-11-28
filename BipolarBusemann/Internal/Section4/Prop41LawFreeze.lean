module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.StepLoc
public import BipolarBusemann.Internal.Infinite.CycMap
public import BipolarBusemann.Internal.Infinite.EmbRun
public import BipolarBusemann.Internal.KMSW.InvFace
public import BipolarBusemann.Internal.KMSW.GeoEast
public import BipolarBusemann.Internal.KMSW.KMapStep
public import BipolarBusemann.Internal.Quadrant.Persist

/-!
# Prop 4.1 (packet B5a): frozen vertices of a stage

A vertex `v` of a stage `s` is *frozen* (`p41Fz s v`) if it is not an end of an edge of the upper-left or
upper-right boundary and is not the terminal vertex of the last lower-right edge.  Such a vertex receives
no new edge in later stages, keeps the flags of its edges, and keeps the rotation (`leftNb`) of its darts.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- `a` is an end of the edge `e` of the state `s`. -/
def p41End (s : KState) (e a : ℕ) : Prop := (s.edge e).tail = a ∨ (s.edge e).head = a

/-- The vertices that a later step may touch: the ends of the edges of `UL` and `UR` and the terminal
vertex of the last edge of `LR`. -/
def p41Act (s : KState) (a : ℕ) : Prop :=
  (∃ e ∈ s.UL, p41End s e a) ∨ (∃ e ∈ s.UR, p41End s e a) ∨ (∃ e ∈ s.LR.getLast?, (s.edge e).head = a)

/-- A frozen vertex: an existing vertex that no step can touch any more. -/
def p41Fz (s : KState) (v : ℕ) : Prop := v < s.nv ∧ ¬ p41Act s v

theorem p41_active_end {s : KState} (hs : Good s) : p41Act s (s.edge s.active).head :=
  Or.inl ⟨s.active, hs.inv.wf.active_mem, Or.inr rfl⟩

theorem p41_fu_act {s : KState} (hs : Good s) (x : ℕ) : p41Act s (fu s x) := by
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.inv.wf.ne
  have hjk : fj s x < s.UL.length := faceJ_lt x hk
  refine Or.inl ⟨(s.UL.drop (fj s x)).headD 0, ?_, Or.inl rfl⟩
  have := List.head?_drop (l := s.UL) (i := fj s x)
  have h2 : (s.UL.drop (fj s x)).headD 0 = s.UL[fj s x] := by
    simp [List.headD_eq_head?_getD, this, hjk]
  rw [h2]; exact List.getElem_mem _

/-- New edges of a step have ends that are old active vertices or new vertices. -/
theorem p41_new_ends {s : KState} (hs : Good s) (t : Step) {f : ℕ} (hf1 : s.E.length ≤ f)
    (hf2 : f < (s.step t).E.length) {a : ℕ}
    (ha : ((s.step t).edge f).tail = a ∨ ((s.step t).edge f).head = a) : p41Act s a ∨ s.nv ≤ a := by
  cases t with
  | east =>
    change (s.stepEast.edge f).tail = a ∨ (s.stepEast.edge f).head = a at ha
    cases hUR : s.UR with
    | nil =>
      obtain ⟨hE, -⟩ := stepEast_nil_fields s hUR
      have hlen : s.stepEast.E.length = s.E.length + 1 := by rw [hE]; simp
      have hfe : f = s.E.length := by
        have : f < s.stepEast.E.length := hf2
        omega
      subst hfe
      have hed : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
        rw [edge_def, hE, List.getElem?_append_right (le_refl _)]; simp
      rw [hed] at ha
      rcases ha with h | h
      · left; rw [← h]; exact p41_active_end hs
      · right; simp only at h; omega
    | cons e UR' =>
      exfalso
      have := (stepEast_cons_edge hs.inv.wf hUR).2.2.1
      have h2 : f < s.stepEast.E.length := hf2
      omega
  | face x y =>
    change ((s.stepFace x y).edge f).tail = a ∨ ((s.stepFace x y).edge f).head = a at ha
    have hlen := face_len s x y
    have h2 : f < (s.stepFace x y).E.length := hf2
    by_cases h1 : f < s.E.length + fm s x
    · obtain ⟨i, rfl⟩ : ∃ i, f = s.E.length + i := ⟨f - s.E.length, by omega⟩
      rw [face_nR s x y (by omega)] at ha
      rcases ha with h | h
      · right; simp only at h; omega
      · simp only at h
        split_ifs at h
        · right; omega
        · left; rw [← h]; exact p41_fu_act hs x
    · by_cases h3 : f = s.E.length + fm s x
      · subst h3
        rw [face_lam] at ha
        simp only [faceLam] at ha
        rcases ha with h | h
        · split_ifs at h
          · right; omega
          · left; rw [← h]; exact p41_fu_act hs x
        · split_ifs at h
          · right; omega
          · left; rw [← h]; exact p41_active_end hs
      · obtain ⟨i, rfl⟩ : ∃ i, f = s.E.length + fm s x + 1 + i := ⟨f - s.E.length - fm s x - 1, by omega⟩
        rw [face_mR s x y (by omega)] at ha
        rcases ha with h | h
        · right; simp only at h; omega
        · simp only at h
          split_ifs at h
          · right; omega
          · left; rw [← h]; exact p41_active_end hs


theorem p41_nv_le (s : KState) (t : Step) : s.nv ≤ (s.step t).nv := by
  cases t with
  | east =>
    show s.nv ≤ s.stepEast.nv
    cases hUR : s.UR with
    | nil => rw [(stepEast_nil_fields s hUR).2.2.2.2.2.1]; omega
    | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).2.2.2.2.2.1]
  | face x y => show s.nv ≤ (s.stepFace x y).nv; rw [stepFace_nv]; omega

theorem p41_end_trans {s : KState} (hs : Good s) (t : Step) {f a : ℕ}
    (hf : f < (s.step t).E.length) (h : p41End (s.step t) f a) :
    (f < s.E.length ∧ p41End s f a) ∨ (s.E.length ≤ f ∧ (p41Act s a ∨ s.nv ≤ a)) := by
  by_cases hf' : f < s.E.length
  · left
    refine ⟨hf', ?_⟩
    obtain ⟨h1, h2⟩ := step_edge_ends s hs.inv t hf'
    unfold p41End at h ⊢
    rw [← h1, ← h2]; exact h
  · right
    exact ⟨by omega, p41_new_ends hs t (by omega) hf h⟩

theorem p41_act_step {s : KState} (hs : Good s) (t : Step) {a : ℕ} (h : p41Act (s.step t) a) :
    p41Act s a ∨ s.nv ≤ a := by
  have hs' := (hs.step t).inv.wf
  have key : ∀ f, f < (s.step t).E.length → p41End (s.step t) f a →
      (f ∈ s.UL ∨ f ∈ s.UR) ∨ s.E.length ≤ f → p41Act s a ∨ s.nv ≤ a := by
    intro f hf hend hmem
    rcases p41_end_trans hs t hf hend with ⟨hlt, hend'⟩ | ⟨-, hr⟩
    · rcases hmem with hm | hm
      · rcases hm with hm | hm
        · exact Or.inl (Or.inl ⟨f, hm, hend'⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨f, hm, hend'⟩))
      · omega
    · exact hr
  have hlt : ∀ f, f ∈ (s.step t).UL ∨ f ∈ (s.step t).UR ∨ f ∈ (s.step t).LR →
      f < (s.step t).E.length := fun f hf => hs'.lt f (by
    simp only [List.mem_append]; tauto)
  rcases h with ⟨e1, he1, hend⟩ | ⟨e1, he1, hend⟩ | ⟨e1, he1, hend⟩
  · refine key e1 (hlt e1 (Or.inl he1)) hend ?_
    cases t with
    | east =>
      cases hUR : s.UR with
      | nil =>
        obtain ⟨-, hUL, -⟩ := stepEast_nil_fields s hUR
        change e1 ∈ s.stepEast.UL at he1
        rw [hUL] at he1
        rcases List.mem_append.1 he1 with h | h
        · exact Or.inl (Or.inl h)
        · right; simp only [List.mem_singleton] at h; omega
      | cons e UR' =>
        obtain ⟨-, hUL, -⟩ := stepEast_cons_fields s e UR' hUR
        change e1 ∈ s.stepEast.UL at he1
        rw [hUL] at he1
        rcases List.mem_append.1 he1 with h | h
        · exact Or.inl (Or.inl h)
        · simp only [List.mem_singleton] at h; subst h; exact Or.inl (Or.inr (by simp [hUR]))
    | face x y =>
      change e1 ∈ (s.stepFace x y).UL at he1
      rw [stepFace_UL] at he1
      rcases List.mem_append.1 he1 with h | h
      · exact Or.inl (Or.inl (List.mem_of_mem_take h))
      · right; simp only [List.mem_singleton] at h; omega
  · refine key e1 (hlt e1 (Or.inr (Or.inl he1))) hend ?_
    cases t with
    | east =>
      cases hUR : s.UR with
      | nil =>
        obtain ⟨-, -, hUR2, -⟩ := stepEast_nil_fields s hUR
        change e1 ∈ s.stepEast.UR at he1
        rw [hUR2] at he1; simp at he1
      | cons e UR' =>
        obtain ⟨-, -, hUR2, -⟩ := stepEast_cons_fields s e UR' hUR
        change e1 ∈ s.stepEast.UR at he1
        rw [hUR2] at he1
        exact Or.inl (Or.inr (by simp [hUR, he1]))
    | face x y =>
      change e1 ∈ (s.stepFace x y).UR at he1
      rw [stepFace_UR] at he1
      rcases List.mem_append.1 he1 with h | h
      · right
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
        omega
      · exact Or.inl (Or.inr h)
  · obtain ⟨hmem, hhead⟩ := And.intro he1 hend
    have hE1 : e1 < (s.step t).E.length := hlt e1 (Or.inr (Or.inr (List.mem_of_getLast? hmem)))
    by_cases hold : e1 < s.E.length
    · -- old edge
      have hLR : (s.step t).LR.getLast? = s.LR.getLast? ∨
          (s.step t).LR.getLast? = some s.E.length := by
        cases t with
        | east =>
          cases hUR : s.UR with
          | nil =>
            right
            obtain ⟨-, -, -, hLR, -⟩ := stepEast_nil_fields s hUR
            change s.stepEast.LR.getLast? = _
            rw [hLR]; simp
          | cons e UR' =>
            left
            obtain ⟨-, -, -, hLR, -⟩ := stepEast_cons_fields s e UR' hUR
            change s.stepEast.LR.getLast? = _
            rw [hLR]
        | face x y =>
          left
          change (s.stepFace x y).LR.getLast? = _
          rw [stepFace_LR]
      rcases hLR with h | h
      · rw [h] at hmem
        refine Or.inl (Or.inr (Or.inr ⟨e1, hmem, ?_⟩))
        rw [← (step_edge_ends s hs.inv t hold).2]; exact hhead
      · rw [h] at hmem
        simp only [Option.mem_def, Option.some.injEq] at hmem
        omega
    · exact p41_new_ends hs t (by omega) hE1 (Or.inr hhead)


theorem p41_prv_append {P P2 Q T : List ℕ} {d : ℕ} (h1 : (P ++ Q).Nodup) (h2 : (P2 ++ Q ++ T).Nodup)
    (hd : d ∈ Q) (hpos : 0 < Q.idxOf d) :
    CycPart.prv (P ++ Q) d = CycPart.prv (P2 ++ Q ++ T) d := by
  have hdP : d ∉ P := fun hm => (List.nodup_append.1 h1).2.2 d hm d hd rfl
  have hdP2 : d ∉ P2 := by
    have : (P2 ++ Q).Nodup := (List.nodup_append.1 (by simpa [List.append_assoc] using h2 :
      (P2 ++ Q ++ T).Nodup)).1
    exact fun hm => (List.nodup_append.1 this).2.2 d hm d hd rfl
  have hQlt : Q.idxOf d < Q.length := List.idxOf_lt_length_iff.mpr hd
  have e1 : CycPart.prv (P ++ Q) d = Q.getD (Q.idxOf d - 1) 0 := by
    unfold CycPart.prv
    rw [List.idxOf_append_of_notMem hdP]
    have hlen : (P ++ Q).length = P.length + Q.length := by simp
    rw [hlen]
    have : (P.length + Q.idxOf d + (P.length + Q.length) - 1) % (P.length + Q.length) =
        P.length + (Q.idxOf d - 1) := by
      have : P.length + Q.idxOf d + (P.length + Q.length) - 1 =
          (P.length + (Q.idxOf d - 1)) + (P.length + Q.length) := by omega
      rw [this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    simp
  have e2 : CycPart.prv (P2 ++ Q ++ T) d = Q.getD (Q.idxOf d - 1) 0 := by
    unfold CycPart.prv
    have hmem : d ∈ P2 ++ Q := List.mem_append_right _ hd
    rw [List.idxOf_append_of_mem hmem, List.idxOf_append_of_notMem hdP2]
    have hlen : (P2 ++ Q ++ T).length = P2.length + Q.length + T.length := by simp [List.length_append]; omega
    rw [hlen]
    have : (P2.length + Q.idxOf d + (P2.length + Q.length + T.length) - 1) %
        (P2.length + Q.length + T.length) = P2.length + (Q.idxOf d - 1) := by
      have : P2.length + Q.idxOf d + (P2.length + Q.length + T.length) - 1 =
          (P2.length + (Q.idxOf d - 1)) + (P2.length + Q.length + T.length) := by omega
      rw [this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    have : P2.length + (Q.idxOf d - 1) - P2.length = Q.idxOf d - 1 := by omega
    rw [this]
  rw [e1, e2]


theorem p41_outer_step {s : KState} (t : Step) (hs : Good s) :
    ∃ P2 T : List ℕ, (s.step t).outerCycle = P2 ++
      (s.LR.reverse.map (fun e => 2 * e + 1) ++ s.LL.reverse.map (fun e => 2 * e + 1)) ++ T := by
  cases t with
  | east =>
    cases hUR : s.UR with
    | nil =>
      obtain ⟨-, hUL, hUR2, hLR, hLL, -⟩ := stepEast_nil_fields s hUR
      refine ⟨s.UL.map (fun e => 2 * e) ++ [2 * s.E.length, 2 * s.E.length + 1], [], ?_⟩
      change s.stepEast.outerCycle = _
      simp [outerCycle, hUL, hUR2, hLR, hLL, hUR, List.map_append, List.reverse_append]
    | cons e UR' =>
      obtain ⟨-, hUL, hUR2, hLR, hLL, -⟩ := stepEast_cons_fields s e UR' hUR
      refine ⟨s.UL.map (fun e => 2 * e) ++ [2 * e] ++ UR'.map (fun e => 2 * e), [], ?_⟩
      change s.stepEast.outerCycle = _
      simp [outerCycle, hUL, hUR2, hLR, hLL, hUR, List.map_append, List.reverse_append]
  | face x y =>
    refine ⟨(s.UL.take (fj s x)).map (fun e => 2 * e) ++ [2 * (s.E.length + fm s x)] ++
      ((List.range y).map (fun i => s.E.length + fm s x + 1 + i)).map (fun e => 2 * e) ++
      s.UR.map (fun e => 2 * e),
      (((List.range (fm s x)).map (fun i => s.E.length + i)).reverse.map (fun e => 2 * e + 1)), ?_⟩
    change (s.stepFace x y).outerCycle = _
    simp [outerCycle, stepFace_UL, stepFace_UR, stepFace_LR, stepFace_LL, List.map_append,
      List.reverse_append]


theorem p41_outer_nodup {s : KState} (hs : Good s) : s.outerCycle.Nodup := by
  have h1 : s.cycles.flatten.Nodup := hs.perm.nodup_iff.mpr List.nodup_range
  simp only [cycles, List.flatten_cons] at h1
  exact (List.nodup_append.mp h1).1

theorem p41_leftNb_step {s : KState} (hs : Good s) (t : Step) {d : ℕ} (hd : d < 2 * s.E.length)
    (hv : ¬ p41Act s (s.vt d)) : (s.step t).leftNb d = s.leftNb d := by
  have hs' := hs.step t
  unfold leftNb
  by_cases hO : d ∈ s.outerCycle
  · -- an outer dart away from the active boundary
    set Q : List ℕ := s.LR.reverse.map (fun e => 2 * e + 1) ++ s.LL.reverse.map (fun e => 2 * e + 1)
      with hQ
    set P : List ℕ := s.UL.map (fun e => 2 * e) ++ s.UR.map (fun e => 2 * e) with hP
    have hOPQ : s.outerCycle = P ++ Q := by
      simp [outerCycle, hP, hQ, List.append_assoc]
    have hdP : d ∉ P := by
      intro hm
      apply hv
      rcases List.mem_append.1 hm with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
        exact Or.inl ⟨e, he, Or.inl (by rw [vt_fwd])⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
        exact Or.inr (Or.inl ⟨e, he, Or.inl (by rw [vt_fwd])⟩)
    have hdQ : d ∈ Q := by
      rw [hOPQ] at hO
      rcases List.mem_append.1 hO with h | h
      · exact absurd h hdP
      · exact h
    have hpos : 0 < Q.idxOf d := by
      obtain ⟨a, l, hal⟩ : ∃ a l, s.LR.reverse = a :: l := by
        cases h : s.LR.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hs.inv.lrne
        | cons a l => exact ⟨a, l, rfl⟩
      have hne : d ≠ 2 * a + 1 := by
        intro hda
        apply hv
        refine Or.inr (Or.inr ⟨a, ?_, ?_⟩)
        · rw [List.getLast?_eq_head?_reverse, hal]; rfl
        · rw [hda, vt_bwd]
      have : Q = (2 * a + 1) :: (l.map (fun e => 2 * e + 1) ++ s.LL.reverse.map (fun e => 2 * e + 1)) := by
        rw [hQ, hal]; simp
      rw [this, List.idxOf_cons_ne _ (Ne.symm hne)]
      omega
    obtain ⟨P2, T, hO'⟩ := p41_outer_step t hs
    have hdO' : d ∈ (s.step t).outerCycle := by
      rw [hO']
      exact List.mem_append_left _ (List.mem_append_right _ hdQ)
    have e1 := phiInv?_of_mem (s := s) (hs.perm.nodup_iff.mpr List.nodup_range)
      (outerCycle_mem_cycles s) hO
    have e2 := phiInv?_of_mem (s := s.step t) (hs'.perm.nodup_iff.mpr List.nodup_range)
      (outerCycle_mem_cycles (s.step t)) hdO'
    rw [e1, e2, hOPQ, hO']
    congr 2
    refine (p41_prv_append ?_ ?_ hdQ hpos).symm
    · rw [← hOPQ]; exact p41_outer_nodup hs
    · rw [← hO']; exact p41_outer_nodup hs'
  · obtain ⟨-, -, -, h4⟩ := Loc.phi_transport hs hs' (Loc.step hs t) hd hO
    have hid : pD id = id := funext pD_id
    rw [hid, Option.map_id] at h4
    have h5 : (s.step t).phiInv? d = s.phiInv? d := h4
    rw [h5]


theorem p41_fz_step {s : KState} (hs : Good s) (t : Step) {v : ℕ} (h : p41Fz s v) :
    p41Fz (s.step t) v := by
  refine ⟨lt_of_lt_of_le h.1 (p41_nv_le s t), fun hact => ?_⟩
  rcases p41_act_step hs t hact with h1 | h1
  · exact h.2 h1
  · exact absurd h.1 (by omega)

theorem p41_no_new {s : KState} (hs : Good s) (t : Step) {v : ℕ} (h : p41Fz s v) {y : ℕ}
    (hy : y < 2 * (s.step t).E.length) (hvy : (s.step t).vt y = v) : y < 2 * s.E.length := by
  by_contra hc
  have hf1 : s.E.length ≤ y / 2 := by omega
  have hf2 : y / 2 < (s.step t).E.length := by omega
  have hend : ((s.step t).edge (y / 2)).tail = v ∨ ((s.step t).edge (y / 2)).head = v := by
    unfold vt at hvy
    split_ifs at hvy
    · exact Or.inl hvy
    · exact Or.inr hvy
  rcases p41_new_ends hs t hf1 hf2 hend with h1 | h1
  · exact h.2 h1
  · exact absurd h.1 (by omega)

theorem p41_flag_step {s : KState} (hs : Good s) (t : Step) {v : ℕ} (h : p41Fz s v) {f : ℕ}
    (hf : f < s.E.length) (hend : p41End s f v) :
    ((s.step t).edge f).missing = (s.edge f).missing := by
  by_contra hne
  obtain ⟨-, hUR⟩ := step_missing_old hs.inv t hf hne
  have hmem : f ∈ s.UR := by
    cases hu : s.UR with
    | nil => rw [hu] at hUR; simp at hUR
    | cons a l => rw [hu] at hUR; simp at hUR; simp [hUR]
  exact h.2 (Or.inr (Or.inl ⟨f, hmem, hend⟩))

end KState

namespace KState

theorem p41_fz_stageN (ζ : ℕ → Step) {k k' : ℕ} (hk : k ≤ k') {v : ℕ} (h : p41Fz (stageN ζ k) v) :
    p41Fz (stageN ζ k') v := by
  induction k', hk using Nat.le_induction with
  | base => exact h
  | succ k' hk' ih => rw [stageN_succ]; exact p41_fz_step (good_stageN ζ k') _ ih

theorem p41_leftNb_stageN (ζ : ℕ → Step) {k k' : ℕ} (hk : k ≤ k') {d : ℕ}
    (hd : d < 2 * (stageN ζ k).E.length) (h : p41Fz (stageN ζ k) ((stageN ζ k).vt d)) :
    (stageN ζ k').leftNb d = (stageN ζ k).leftNb d := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ k' hk' ih =>
    have hd' : d < 2 * (stageN ζ k').E.length := by
      have := stageN_E_mono ζ hk'; omega
    have hfz := p41_fz_stageN ζ hk' h
    rw [stageN_succ, p41_leftNb_step (good_stageN ζ k') _ hd' (by
      rw [vt_stageN ζ hk' hd]; exact hfz.2), ih]

theorem p41_dart_stageN (ζ : ℕ → Step) {k k' : ℕ} (hk : k ≤ k') {v : ℕ} (h : p41Fz (stageN ζ k) v)
    {y : ℕ} (hy : y < 2 * (stageN ζ k').E.length) (hvy : (stageN ζ k').vt y = v) :
    y < 2 * (stageN ζ k).E.length := by
  induction k', hk using Nat.le_induction with
  | base => exact hy
  | succ k' hk' ih =>
    rw [stageN_succ] at hy hvy
    have hy2 := p41_no_new (good_stageN ζ k') _ (p41_fz_stageN ζ hk' h) hy hvy
    have hv2 : (stageN ζ k').vt y = v := by
      rw [← vt_step (good_stageN ζ k') (ζ k') hy2]; exact hvy
    exact ih hy2 hv2

theorem p41_flag_stageN (ζ : ℕ → Step) {k k' : ℕ} (hk : k ≤ k') {v : ℕ} (h : p41Fz (stageN ζ k) v)
    {f : ℕ} (hf : f < (stageN ζ k).E.length) (hend : p41End (stageN ζ k) f v) :
    ((stageN ζ k').edge f).missing = ((stageN ζ k).edge f).missing := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ k' hk' ih =>
    have hf' : f < (stageN ζ k').E.length := by
      have := stageN_E_mono ζ hk'; omega
    have hend' : p41End (stageN ζ k') f v := by
      obtain ⟨-, h2, h3, -⟩ := BipolarBusemann.Internal.Quadrant.stageN_edge_old ζ hk' hf
      unfold p41End at hend ⊢
      rw [h2, h3]; exact hend
    rw [stageN_succ, p41_flag_step (good_stageN ζ k') _ (p41_fz_stageN ζ hk' h) hf' hend', ih]

end KState

end BipolarBusemann

end
