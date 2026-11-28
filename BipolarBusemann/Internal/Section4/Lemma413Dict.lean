module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Rot

/-!
# Lemma 4.13 (packet B3F), BR2: the dictionary `DictB` along the steps

* `dict_stepOther`: a step of `s` that creates no edge of `D` and does not activate an edge of the image of
  `ι` (an `S_2` step) keeps the dictionary with the same `ŝ`;
* `dict_stepEast`, `dict_stepFace`: the same step applied to `s` and to `ŝ` (an `S_1` step) extends the
  dictionary (`extMap`: the new edge and vertex ids correspond in order), provided the upper-right lists
  correspond and, for a face step, the consumed edges lie in the corresponding blocks of the upper-left
  lists.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- Extension of a dictionary to the new ids: ids `< n` are mapped by `ι`, the id `n + i` to `m + i`. -/
def extMap (ι : ℕ → ℕ) (n m : ℕ) (a : ℕ) : ℕ := if a < n then ι a else m + (a - n)

theorem extMap_old (ι : ℕ → ℕ) {n m a : ℕ} (h : a < n) : extMap ι n m a = ι a := by
  simp [extMap, h]

theorem extMap_new (ι : ℕ → ℕ) (n m i : ℕ) : extMap ι n m (n + i) = m + i := by
  simp [extMap]

theorem map_extMap_old (ι : ℕ → ℕ) {n m : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a < n) :
    l.map (extMap ι n m) = l.map ι :=
  List.map_congr_left fun a ha => extMap_old ι (h a ha)

theorem edge_append_left' {s s' : KState} {R : List ERec} (hE : s'.E = s.E ++ R) {f : ℕ}
    (hf : f < s.E.length) : s'.edge f = s.edge f := by
  rw [KState.edge_def, hE, List.getElem?_append_left hf, ← KState.edge_def]

/-- A step of `s` creating no edge of `D` and not activating an edge of the image of `ι`. -/
theorem dict_stepOther {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ}
    (h : DictB s ŝ D ι ν) (t : Step)
    (hne : t = Step.east → s.UR ≠ [])
    (hpop : t = Step.east → ∀ e u, s.UR = e :: u → ∀ a, a < ŝ.E.length → ι a ≠ e)
    (hD : ∀ e, s.E.length ≤ e → e < (s.step t).E.length → e ∉ D) :
    DictB (s.step t) ŝ D ι ν := by
  have hlen := step_E_length_le s t
  have hrec : ∀ a, a < ŝ.E.length → (s.step t).edge (ι a) = s.edge (ι a) := by
    intro a ha
    have hia := (h.rng a ha).1
    cases t with
    | east =>
      show s.stepEast.edge (ι a) = _
      cases hU : s.UR with
      | nil => exact absurd hU (hne rfl)
      | cons e u =>
        obtain ⟨hE, -⟩ := KState.stepEast_cons_fields s e u hU
        rw [KState.edge_of_E_eq s _ hE (ι a)]
        have : ¬ e = ι a := fun h' => hpop rfl e u hU a ha h'.symm
        simp [this]
    | face x y => exact KState.face_old s x y hia
  have hnv : s.nv ≤ (s.step t).nv := by
    cases t with
    | east =>
      show s.nv ≤ s.stepEast.nv
      cases hU : s.UR with
      | nil => exact absurd hU (hne rfl)
      | cons e u =>
        obtain ⟨-, -, -, -, -, hn, -⟩ := KState.stepEast_cons_fields s e u hU
        rw [hn]
    | face x y => simp only [KState.step, KState.stepFace_nv]; omega
  have hLR : (s.step t).LR = s.LR := by
    cases t with
    | east =>
      show s.stepEast.LR = s.LR
      cases hU : s.UR with
      | nil => exact absurd hU (hne rfl)
      | cons e u =>
        obtain ⟨-, -, -, hl, -⟩ := KState.stepEast_cons_fields s e u hU
        exact hl
    | face x y => simp only [KState.step, KState.stepFace_LR]
  refine ⟨h.inj, fun a ha => ⟨lt_of_lt_of_le (h.rng a ha).1 hlen, (h.rng a ha).2⟩, ?_, ?_, h.νinj,
    fun v hv => lt_of_lt_of_le (h.νlt v hv) hnv,
    fun rl hrl => (step_faces_prefix s t).subset (h.faces rl hrl), h.LL, by rw [hLR, h.LR], h.root⟩
  · intro e he heD
    by_cases h1 : e < s.E.length
    · exact h.surj e h1 heD
    · exact absurd heD (hD e (by omega) he)
  · intro a ha
    rw [hrec a ha, h.erec a ha]

/-- Appending corresponding new edges and vertices to both states. -/
theorem dictB_append {s ŝ s' ŝ' : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hŝ : KState.Good ŝ)
    (h : DictB s ŝ D ι ν) {R Rh : List ERec} (hE : s'.E = s.E ++ R) (hÊ : ŝ'.E = ŝ.E ++ Rh)
    (hlen : R.length = Rh.length)
    (hrec : ∀ i, i < Rh.length → s'.edge (s.E.length + i) =
      ⟨extMap ν ŝ.nv s.nv (ŝ'.edge (ŝ.E.length + i)).tail,
        extMap ν ŝ.nv s.nv (ŝ'.edge (ŝ.E.length + i)).head, (ŝ'.edge (ŝ.E.length + i)).missing⟩)
    (hnv : ŝ.nv ≤ ŝ'.nv) (hnv' : s'.nv = s.nv + (ŝ'.nv - ŝ.nv))
    (hD : ∀ e, s.E.length ≤ e → e < s'.E.length → e ∈ D)
    (hsub : ∀ rl ∈ s.faces, rl ∈ s'.faces)
    (hfaces : ∀ rl ∈ ŝ'.faces, rl ∈ ŝ.faces ∨
      (rl.1.map (extMap ι ŝ.E.length s.E.length), rl.2.map (extMap ι ŝ.E.length s.E.length)) ∈
        s'.faces)
    (hLL : ŝ'.LL = []) (hLR : s'.LR = ŝ'.LR.map (extMap ι ŝ.E.length s.E.length)) :
    DictB s' ŝ' D (extMap ι ŝ.E.length s.E.length) (extMap ν ŝ.nv s.nv) := by
  have hl' : s'.E.length = s.E.length + Rh.length := by rw [hE, List.length_append, hlen]
  have hlh' : ŝ'.E.length = ŝ.E.length + Rh.length := by rw [hÊ, List.length_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hLL, hLR, ?_⟩
  · intro a b ha hb hab
    unfold extMap at hab
    by_cases h1 : a < ŝ.E.length <;> by_cases h2 : b < ŝ.E.length
    · simp only [h1, h2, ↓reduceIte] at hab
      exact h.inj a b h1 h2 hab
    · simp only [h1, h2, ↓reduceIte] at hab
      have := (h.rng a h1).1
      omega
    · simp only [h1, h2, ↓reduceIte] at hab
      have := (h.rng b h2).1
      omega
    · simp only [h1, h2, ↓reduceIte] at hab
      omega
  · intro a ha
    by_cases h1 : a < ŝ.E.length
    · rw [extMap_old ι h1]
      exact ⟨by have := (h.rng a h1).1; omega, (h.rng a h1).2⟩
    · have h2 : extMap ι ŝ.E.length s.E.length a = s.E.length + (a - ŝ.E.length) := by
        simp [extMap, h1]
      rw [h2]
      exact ⟨by omega, hD _ (by omega) (by omega)⟩
  · intro e he heD
    by_cases h1 : e < s.E.length
    · obtain ⟨a, ha, hia⟩ := h.surj e h1 heD
      exact ⟨a, by omega, by rw [extMap_old ι ha, hia]⟩
    · refine ⟨ŝ.E.length + (e - s.E.length), by omega, ?_⟩
      rw [extMap_new]
      omega
  · intro a ha
    by_cases h1 : a < ŝ.E.length
    · rw [extMap_old ι h1, edge_append_left' hE (h.rng a h1).1, edge_append_left' hÊ h1, h.erec a h1]
      have hv := hŝ.inv.wf.edge_lt h1
      rw [extMap_old ν hv.1, extMap_old ν hv.2]
    · obtain ⟨i, rfl⟩ : ∃ i, a = ŝ.E.length + i := ⟨a - ŝ.E.length, by omega⟩
      rw [extMap_new]
      exact hrec i (by omega)
  · intro u v hu hv huv
    unfold extMap at huv
    by_cases h1 : u < ŝ.nv <;> by_cases h2 : v < ŝ.nv
    · simp only [h1, h2, ↓reduceIte] at huv
      exact h.νinj u v h1 h2 huv
    · simp only [h1, h2, ↓reduceIte] at huv
      have := h.νlt u h1
      omega
    · simp only [h1, h2, ↓reduceIte] at huv
      have := h.νlt v h2
      omega
    · simp only [h1, h2, ↓reduceIte] at huv
      omega
  · intro v hv
    unfold extMap
    by_cases h1 : v < ŝ.nv
    · simp only [h1, ↓reduceIte]
      have := h.νlt v h1
      omega
    · simp only [h1, ↓reduceIte]
      omega
  · intro rl hrl
    rcases hfaces rl hrl with h1 | h1
    · have hlt := KState.WfP.face_lt hŝ.inv.wf h1
      rw [map_extMap_old ι (fun a ha => hlt a (List.mem_append_left _ ha)),
        map_extMap_old ι (fun a ha => hlt a (List.mem_append_right _ ha))]
      exact hsub _ (h.faces rl h1)
    · exact h1
  · rw [extMap_old ι hŝ.E_pos]
    exact h.root

theorem lrV_dict {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hŝ : KState.Good ŝ)
    (h : DictB s ŝ D ι ν) : lrV s = ν (lrV ŝ) := by
  unfold lrV
  rw [h.LR, List.getLast?_map]
  obtain ⟨l, hl⟩ : ∃ l, ŝ.LR.getLast? = some l := by
    rcases hc : ŝ.LR.getLast? with _ | l
    · exact absurd (List.getLast?_eq_none_iff.mp hc) hŝ.inv.lrne
    · exact ⟨l, rfl⟩
  have hlt : l < ŝ.E.length := hŝ.inv.wf.lt l (by simp [List.mem_of_getLast? hl])
  rw [hl]
  simp only [Option.map_some, Option.getD_some]
  rw [h.erec l hlt]

/-- **An east step applied to both states.** -/
theorem dict_stepEast {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ}
    (hŝ : KState.Good ŝ) (h : DictB s ŝ D ι ν) (hUR : s.UR = ŝ.UR.map ι)
    (hsk : sinkV s = lrV s) (hŝk : sinkV ŝ = lrV ŝ)
    (hD : ∀ e, s.E.length ≤ e → e < s.stepEast.E.length → e ∈ D) :
    ∃ ι' ν', DictB s.stepEast ŝ.stepEast D ι' ν' ∧ s.stepEast.UR = ŝ.stepEast.UR.map ι' ∧
      (∀ a, a < ŝ.E.length → ι' a = ι a) ∧
      ∃ â, ŝ.stepEast.UL = ŝ.UL ++ [â] ∧ s.stepEast.UL = s.UL ++ [ι' â] := by
  cases hÛ : ŝ.UR with
  | nil =>
    have hU : s.UR = [] := by rw [hUR, hÛ]; rfl
    obtain ⟨hE, hUL, hUR', hLR, -, hnv, hfa⟩ := KState.stepEast_nil_fields s hU
    obtain ⟨hÊ, hÛL, hÛR', hLhR, hLhL, hnhv, hfha⟩ := KState.stepEast_nil_fields ŝ hÛ
    have hhead : (s.edge s.active).head = ν (ŝ.edge ŝ.active).head := by
      have h1 : sinkV s = (s.edge s.active).head := by simp [sinkV, hU]
      have h2 : sinkV ŝ = (ŝ.edge ŝ.active).head := by simp [sinkV, hÛ]
      rw [← h1, ← h2, hsk, hŝk, lrV_dict hŝ h]
    have hact : ŝ.active < ŝ.E.length := hŝ.inv.wf.lt _ (by simp [hŝ.inv.wf.active_mem])
    have hD' := dictB_append hŝ h hE hÊ rfl (by
        intro i hi
        simp only [List.length_singleton] at hi
        have : i = 0 := by omega
        subst this
        have e1 : s.stepEast.edge (s.E.length + 0) = ⟨(s.edge s.active).head, s.nv, false⟩ := by
          simp [KState.edge_def, hE]
        have e2 : ŝ.stepEast.edge (ŝ.E.length + 0) = ⟨(ŝ.edge ŝ.active).head, ŝ.nv, false⟩ := by
          simp [KState.edge_def, hÊ]
        rw [e1, e2]
        simp only
        rw [extMap_old ν (hŝ.inv.wf.edge_lt hact).2, ← hhead]
        have := extMap_new ν ŝ.nv s.nv 0
        simp only [Nat.add_zero] at this
        rw [this])
      (by rw [hnhv]; omega) (by rw [hnv, hnhv]; omega) hD
      (fun rl hrl => by rw [hfa]; exact hrl) (fun rl hrl => Or.inl (by rw [hfha] at hrl; exact hrl))
      (by rw [hLhL]; exact h.LL)
      (by
        rw [hLR, hLhR, List.map_append, map_extMap_old ι (fun a ha => hŝ.inv.wf.lt a (by simp [ha])),
          h.LR]
        have := extMap_new ι ŝ.E.length s.E.length 0
        simp only [Nat.add_zero] at this
        simp [this])
    refine ⟨_, _, hD', by rw [hUR', hÛR']; rfl, fun a ha => extMap_old ι ha, ŝ.E.length, hÛL, ?_⟩
    rw [hUL]
    have := extMap_new ι ŝ.E.length s.E.length 0
    simp only [Nat.add_zero] at this
    rw [this]
  | cons ê û =>
    have hU : s.UR = ι ê :: û.map ι := by rw [hUR, hÛ]; rfl
    obtain ⟨hE, hUL, hUR', hLR, -, hnv, hfa⟩ := KState.stepEast_cons_fields s _ _ hU
    obtain ⟨hÊ, hÛL, hÛR', hLhR, hLhL, hnhv, hfha⟩ := KState.stepEast_cons_fields ŝ _ _ hÛ
    have hê : ê < ŝ.E.length := hŝ.inv.wf.lt ê (by simp [hÛ])
    have hιê := (h.rng ê hê).1
    have hl : s.stepEast.E.length = s.E.length := by rw [hE]; simp
    have hlh : ŝ.stepEast.E.length = ŝ.E.length := by rw [hÊ]; simp
    refine ⟨ι, ν, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.root⟩, by rw [hUR', hÛR'],
      fun a _ => rfl, ê, hÛL, hUL⟩
    · intro a b ha hb
      rw [hlh] at ha hb
      exact h.inj a b ha hb
    · intro a ha
      rw [hlh] at ha
      rw [hl]
      exact h.rng a ha
    · intro e he
      rw [hl] at he
      rw [hlh]
      exact h.surj e he
    · intro a ha
      rw [hlh] at ha
      rw [KState.edge_of_E_eq s _ hE (ι a), KState.edge_of_E_eq ŝ _ hÊ a]
      by_cases hae : ê = a
      · subst hae
        simp only [↓reduceIte, hιê, hê]
        rw [h.erec ê hê]
      · have : ¬ ι ê = ι a := fun h' => hae (h.inj _ _ hê ha h')
        simp only [this, hae, ↓reduceIte]
        exact h.erec a ha
    · intro u v hu hv
      rw [hnhv] at hu hv
      exact h.νinj u v hu hv
    · intro v hv
      rw [hnhv] at hv
      rw [hnv]
      exact h.νlt v hv
    · intro rl hrl
      rw [hfha] at hrl
      rw [hfa]
      exact h.faces rl hrl
    · rw [hLhL]; exact h.LL
    · rw [hLR, hLhR]; exact h.LR

/-- **A face step applied to both states**, consuming edges of corresponding blocks. -/
theorem dict_stepFace {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ}
    (hŝ : KState.Good ŝ) (h : DictB s ŝ D ι ν) (hUR : s.UR = ŝ.UR.map ι) {P Ph Zh : List ℕ}
    (hUL : s.UL = P ++ Zh.map ι) (hÛL : ŝ.UL = Ph ++ Zh) {x : ℕ} (y : ℕ) (hx : x < Zh.length)
    (hD : ∀ e, s.E.length ≤ e → e < (s.stepFace x y).E.length → e ∈ D) :
    ∃ ι' ν', DictB (s.stepFace x y) (ŝ.stepFace x y) D ι' ν' ∧
      (s.stepFace x y).UR = (ŝ.stepFace x y).UR.map ι' ∧
      (∀ a, a < ŝ.E.length → ι' a = ι a) ∧
      ∃ Zh', (s.stepFace x y).UL = P ++ Zh'.map ι' ∧ (ŝ.stepFace x y).UL = Ph ++ Zh' ∧
        Zh'.length = Zh.length - x := by
  have hk : s.UL.length = P.length + Zh.length := by rw [hUL]; simp
  have hkh : ŝ.UL.length = Ph.length + Zh.length := by rw [hÛL]; simp
  have hfj : KState.fj s x = P.length + (Zh.length - 1 - x) := by
    unfold KState.fj KState.faceJ; omega
  have hfhj : KState.fj ŝ x = Ph.length + (Zh.length - 1 - x) := by
    unfold KState.fj KState.faceJ; omega
  have hfm : KState.fm s x = 0 := by unfold KState.fm KState.faceM; omega
  have hfhm : KState.fm ŝ x = 0 := by unfold KState.fm KState.faceM; omega
  have hZlt : ∀ a ∈ Zh, a < ŝ.E.length := fun a ha => hŝ.inv.wf.lt a (by simp [hÛL, ha])
  have hdrop : s.UL.drop (KState.fj s x) = (Zh.drop (Zh.length - 1 - x)).map ι := by
    rw [hfj, hUL, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left, List.map_drop]
  have hdhrop : ŝ.UL.drop (KState.fj ŝ x) = Zh.drop (Zh.length - 1 - x) := by
    rw [hfhj, hÛL, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]
  have htake : s.UL.take (KState.fj s x) = P ++ (Zh.take (Zh.length - 1 - x)).map ι := by
    rw [hfj, hUL, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.map_take]
  have hthake : ŝ.UL.take (KState.fj ŝ x) = Ph ++ Zh.take (Zh.length - 1 - x) := by
    rw [hfhj, hÛL, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  obtain ⟨c0, C, hC⟩ : ∃ c0 C, Zh.drop (Zh.length - 1 - x) = c0 :: C := by
    cases hd : Zh.drop (Zh.length - 1 - x) with
    | nil => have := List.drop_eq_nil_iff.mp hd; omega
    | cons a l => exact ⟨a, l, rfl⟩
  have hc0 : c0 < ŝ.E.length := hZlt c0 (List.mem_of_mem_drop (by rw [hC]; simp))
  have hfu : KState.fu s x = ν (KState.fu ŝ x) := by
    unfold KState.fu
    rw [hdrop, hdhrop, hC]
    simp only [List.map_cons, List.headD_cons]
    rw [h.erec c0 hc0]
  have hact : s.active = ι ŝ.active := by
    have hne : Zh ≠ [] := by intro h0; rw [h0] at hx; simp at hx
    unfold KState.active
    rw [hUL, hÛL, List.getLast?_append_of_ne_nil _ (by simpa using hne),
      List.getLast?_append_of_ne_nil _ hne, List.getLast?_map]
    rcases hl : Zh.getLast? with _ | l
    · exact absurd (List.getLast?_eq_none_iff.mp hl) hne
    · simp
  have hâct : ŝ.active < ŝ.E.length := hŝ.inv.wf.lt _ (by simp [hŝ.inv.wf.active_mem])
  have hft : KState.ft s = ν (KState.ft ŝ) := by
    unfold KState.ft
    rw [hact, h.erec _ hâct]
  have hfûlt : KState.fu ŝ x < ŝ.nv := by
    unfold KState.fu
    rw [hdhrop, hC]
    exact (hŝ.inv.wf.edge_lt hc0).1
  have hfhtlt : KState.ft ŝ < ŝ.nv := (hŝ.inv.wf.edge_lt hâct).2
  have hE := KState.stepFace_E' s x y
  have hÊ := KState.stepFace_E' ŝ x y
  have hνnew : ∀ i, extMap ν ŝ.nv s.nv (ŝ.nv + i) = s.nv + i := extMap_new ν ŝ.nv s.nv
  have hD' := dictB_append (s' := s.stepFace x y) (ŝ' := ŝ.stepFace x y) hŝ h hE hÊ
    (by simp [KState.faceNR, KState.faceMR, hfm, hfhm])
    (by
      intro i hi
      simp only [KState.faceNR, KState.faceMR, hfhm, List.range_zero, List.map_nil, List.nil_append,
        List.length_cons, List.length_map, List.length_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · have e1 := KState.face_lam s x y
        have e2 := KState.face_lam ŝ x y
        rw [hfm] at e1
        rw [hfhm] at e2
        rw [e1, e2]
        simp only [KState.faceLam, lt_self_iff_false, ↓reduceIte, Nat.add_zero]
        rw [extMap_old ν hfûlt, ← hfu]
        by_cases hy : 0 < y
        · simp only [hy, ↓reduceIte]
          have := hνnew 0
          simp only [Nat.add_zero] at this
          rw [this]
        · simp only [hy, ↓reduceIte]
          rw [extMap_old ν hfhtlt, ← hft]
      · obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
        have e1 := KState.face_mR s x y (i := j) (by omega)
        have e2 := KState.face_mR ŝ x y (i := j) (by omega)
        rw [hfm] at e1
        rw [hfhm] at e2
        simp only [Nat.add_zero] at e1 e2
        rw [show s.E.length + (1 + j) = s.E.length + 1 + j by omega,
          show ŝ.E.length + (1 + j) = ŝ.E.length + 1 + j by omega, e1, e2]
        simp only
        rw [hνnew j]
        by_cases hj : j + 1 < y
        · simp only [hj, ↓reduceIte]
          rw [show ŝ.nv + j + 1 = ŝ.nv + (j + 1) by omega, hνnew]
          simp only [Nat.add_assoc]
        · simp only [hj, ↓reduceIte]
          rw [extMap_old ν hfhtlt, ← hft])
    (by rw [KState.stepFace_nv]; omega)
    (by rw [KState.stepFace_nv, KState.stepFace_nv, hfm, hfhm]; omega) hD
    (fun rl hrl => by rw [KState.stepFace_faces]; exact List.mem_append_left _ hrl)
    (by
      intro rl hrl
      rw [KState.stepFace_faces, List.mem_append, List.mem_singleton] at hrl
      rcases hrl with hrl | rfl
      · exact Or.inl hrl
      · right
        rw [KState.stepFace_faces]
        apply List.mem_append_right
        rw [List.mem_singleton]
        simp only [hfm, hfhm, List.range_zero, List.map_nil, List.nil_append, Nat.add_zero,
          List.map_cons, List.map_map]
        rw [hdhrop, hdrop, map_extMap_old ι (fun a ha => hZlt a (List.mem_of_mem_drop ha))]
        have e0 := extMap_new ι ŝ.E.length s.E.length 0
        simp only [Nat.add_zero] at e0
        rw [e0]
        congr 2
        apply List.map_congr_left
        intro i _
        simp only [Function.comp]
        rw [show ŝ.E.length + 1 + i = ŝ.E.length + (1 + i) by omega, extMap_new]
        omega)
    (by rw [KState.stepFace_LL, hfhm, h.LL]; rfl)
    (by
      rw [KState.stepFace_LR, KState.stepFace_LR, h.LR,
        map_extMap_old ι (fun a ha => hŝ.inv.wf.lt a (by simp [ha]))])
  have hmE : ((List.range y).map fun i => ŝ.E.length + KState.fm ŝ x + 1 + i).map
      (extMap ι ŝ.E.length s.E.length) =
      (List.range y).map fun i => s.E.length + KState.fm s x + 1 + i := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, hfm, hfhm, Nat.add_zero]
    rw [show ŝ.E.length + 1 + i = ŝ.E.length + (1 + i) by omega, extMap_new]
    omega
  have e0 : extMap ι ŝ.E.length s.E.length ŝ.E.length = s.E.length := by
    have := extMap_new ι ŝ.E.length s.E.length 0
    simpa using this
  refine ⟨_, _, hD', ?_, fun a ha => extMap_old ι ha,
    Zh.take (Zh.length - 1 - x) ++ [ŝ.E.length], ?_, ?_, ?_⟩
  · rw [KState.stepFace_UR, KState.stepFace_UR, List.map_append, hmE, hUR,
      map_extMap_old ι (fun a ha => hŝ.inv.wf.lt a (by simp [ha]))]
  · rw [KState.stepFace_UL, htake, hfm, List.map_append,
      map_extMap_old ι (fun a ha => hZlt a (List.mem_of_mem_take ha))]
    simp [e0]
  · rw [KState.stepFace_UL, hthake, hfhm]
    simp
  · simp only [List.length_append, List.length_take, List.length_singleton]
    omega

end BipolarBusemann.Internal.Section4

end
