module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.InvEast
public import BipolarBusemann.Internal.KMSW.FaceFields

/-!
# KMSW procedure: preservation of `Inv` under `stepFace`
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem face_len (s : KState) (x y : ℕ) :
    (s.stepFace x y).E.length = s.E.length + fm s x + 1 + y := by
  rw [stepFace_E]; simp [faceNR, faceMR]; omega

theorem stepFace_E' (s : KState) (x y : ℕ) :
    (s.stepFace x y).E = s.E ++ (faceNR s.nv (fm s x) (fu s x) ++
      (faceLam s.nv (fm s x) y (fu s x) (ft s) :: faceMR (s.nv + fm s x) y (ft s))) := by
  rw [stepFace_E]; simp

theorem face_old (s : KState) (x y : ℕ) {f : ℕ} (hf : f < s.E.length) :
    (s.stepFace x y).edge f = s.edge f := by
  rw [edge_def, stepFace_E', edge_def, List.getElem?_append_left hf]

theorem face_nR (s : KState) (x y : ℕ) {i : ℕ} (hi : i < fm s x) :
    (s.stepFace x y).edge (s.E.length + i) =
      ⟨s.nv + i, if i + 1 < fm s x then s.nv + i + 1 else fu s x, true⟩ := by
  rw [edge_def, stepFace_E', List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [faceNR]; omega)]
  simp [faceNR, hi]

theorem face_lam (s : KState) (x y : ℕ) :
    (s.stepFace x y).edge (s.E.length + fm s x) = faceLam s.nv (fm s x) y (fu s x) (ft s) := by
  rw [edge_def, stepFace_E', List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp [faceNR])]
  simp [faceNR]

theorem face_mR (s : KState) (x y : ℕ) {i : ℕ} (hi : i < y) :
    (s.stepFace x y).edge (s.E.length + fm s x + 1 + i) =
      ⟨s.nv + fm s x + i, if i + 1 < y then s.nv + fm s x + i + 1 else ft s, true⟩ := by
  rw [edge_def, stepFace_E', List.getElem?_append_right (by omega),
    show s.E.length + fm s x + 1 + i - s.E.length = fm s x + (i + 1) by omega,
    List.getElem?_append_right (by simp [faceNR])]
  simp [faceNR, faceMR, hi]

theorem Inv.stepFace {s : KState} (h : Inv s) (x y : ℕ) : Inv (s.stepFace x y) := by
  have hw := h.wf
  have hUL0 := hw.ne
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hUL0
  have hold : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f :=
    fun f hf => face_old s x y hf
  have hnR : ∀ i, i < fm s x → (s.stepFace x y).edge (s.E.length + i) =
      ⟨s.nv + i, if i + 1 < fm s x then s.nv + i + 1 else fu s x, true⟩ :=
    fun i hi => face_nR s x y hi
  have hlam := face_lam s x y
  have hmR : ∀ i, i < y → (s.stepFace x y).edge (s.E.length + fm s x + 1 + i) =
      ⟨s.nv + fm s x + i, if i + 1 < y then s.nv + fm s x + i + 1 else ft s, true⟩ :=
    fun i hi => face_mR s x y hi
  have hlen := face_len s x y
  have hE := stepFace_E' s x y
  have hUL' := stepFace_UL s x y
  have hUR' := stepFace_UR s x y
  have hLR' := stepFace_LR s x y
  have hLL' := stepFace_LL s x y
  have hnv' := stepFace_nv s x y
  have hfa' := stepFace_faces s x y
  have hjk : fj s x < s.UL.length := faceJ_lt x hk
  have hmj : 0 < fm s x → fj s x = 0 := faceM_pos
  obtain ⟨c0, hc0, hu⟩ : ∃ c0, s.UL[fj s x]? = some c0 ∧ fu s x = (s.edge c0).tail := by
    refine ⟨s.UL[fj s x], by simp [hjk], ?_⟩
    unfold fu
    congr 3
    have := List.head?_drop (l := s.UL) (i := fj s x)
    simp [List.headD_eq_head?_getD, this, hjk]
  have hc0mem : c0 ∈ s.UL := List.mem_of_getElem? hc0
  have hc0lt : c0 < s.E.length := hw.lt c0 (by simp [hc0mem])
  have hc0head : fj s x = 0 → c0 = s.UL.headD 0 := by
    intro h0
    rw [h0] at hc0
    cases hUL : s.UL with
    | nil => exact absurd hUL hUL0
    | cons a l => rw [hUL] at hc0; simpa using hc0.symm
  have hu_lt : fu s x < s.nv := by rw [hu]; exact (hw.edge_lt hc0lt).1
  have htold_lt : ft s < s.nv :=
    (hw.edge_lt (hw.lt s.active (by simp [hw.active_mem]))).2
  have hu_pres : (s.edge c0).missing = false := hw.ul c0 hc0mem
  have hold_nv : ∀ f, f < s.E.length → (s.edge f).tail < s.nv ∧ (s.edge f).head < s.nv :=
    fun f hf => hw.edge_lt hf
  have htold : ft s = (s.edge s.active).head := rfl
  generalize s.stepFace x y = s' at *
  generalize fm s x = m at *
  generalize fj s x = j at *
  generalize fu s x = u at *
  generalize ft s = told at *
  have hlamE : s'.edge (s.E.length + m) =
      ⟨if 0 < m then s.nv else u, if 0 < y then s.nv + m else told, false⟩ := by
    rw [hlam]; rfl
  have hactive : s'.active = s.E.length + m := by simp [active, hUL']
  have hcases : ∀ f, f < s.E.length + m + 1 + y → f < s.E.length ∨ (∃ i, i < m ∧ f = s.E.length + i) ∨
      f = s.E.length + m ∨ (∃ i, i < y ∧ f = s.E.length + m + 1 + i) := by
    intro f hf
    by_cases h1 : f < s.E.length
    · exact Or.inl h1
    · by_cases h2 : f < s.E.length + m
      · exact Or.inr (Or.inl ⟨f - s.E.length, by omega, by omega⟩)
      · by_cases h3 : f = s.E.length + m
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr ⟨f - (s.E.length + m + 1), by omega, by omega⟩))
  have hpl : ∀ f, f < s.E.length → (s.edge f).missing = false → True := fun _ _ _ => trivial
  have hold_t : ∀ f, f < s.E.length → (s'.edge f).tail = (s.edge f).tail := fun f hf => by rw [hold f hf]
  have hold_h : ∀ f, f < s.E.length → (s'.edge f).head = (s.edge f).head := fun f hf => by rw [hold f hf]
  have hold_m : ∀ f, f < s.E.length → (s'.edge f).missing = (s.edge f).missing := fun f hf => by rw [hold f hf]
  have hhead' : (s'.edge (s'.UL.headD 0)).tail =
      if 0 < m then s.nv else (s.edge (s.UL.headD 0)).tail := by
    by_cases hj0 : j = 0
    · rw [hUL']
      subst hj0
      simp only [List.take_zero, List.nil_append, List.headD_cons, hlamE]
      split_ifs
      · rfl
      · rw [hu, hc0head rfl]
    · have hm0 : ¬ 0 < m := fun hm => hj0 (hmj hm)
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hUL0
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have ha : a < s.E.length := hw.lt a (by simp [hl])
      rw [hUL', hl]
      simp only [hm0, if_false, List.take_succ_cons, List.cons_append, List.headD_cons, hold a ha]
  have hmemLL : ∀ z, z ∈ s'.LL ↔ (∃ i, i < m ∧ z = s.E.length + i) ∨ z ∈ s.LL := by
    intro z
    rw [hLL']
    simp only [List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨i, hi, rfl⟩ | h)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr h
    · rintro (⟨i, hi, rfl⟩ | h)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr h
  have hmemUR : ∀ z, z ∈ s'.UR ↔ (∃ i, i < y ∧ z = s.E.length + m + 1 + i) ∨ z ∈ s.UR := by
    intro z
    rw [hUR']
    simp only [List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨i, hi, rfl⟩ | h)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr h
    · rintro (⟨i, hi, rfl⟩ | h)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr h
  have hmemUL : ∀ z, z ∈ s'.UL ↔ z ∈ s.UL.take j ∨ z = s.E.length + m := by
    intro z; rw [hUL']; simp
  have hu_ss : 0 < m → u ∈ ssV s := by
    intro hm
    simp [ssV, hu, hc0head (hmj hm)]
  have hssmem : ∀ v, v ∈ ssV s ↔ v = (s.edge (s.UL.headD 0)).tail ∨
      ∃ z ∈ s.LL, (s.edge z).head = v := by
    intro v; simp [ssV]
  have hssmem' : ∀ v, v ∈ ssV s' ↔ v = (if 0 < m then s.nv else (s.edge (s.UL.headD 0)).tail) ∨
      ∃ z, ((∃ i, i < m ∧ z = s.E.length + i) ∨ z ∈ s.LL) ∧ (s'.edge z).head = v := by
    intro v; simp only [ssV, hhead', List.mem_cons, List.mem_map, hmemLL]
  have hss : ∀ v, v ∈ ssV s' ↔ (∃ i, i < m ∧ v = s.nv + i) ∨ v ∈ ssV s := by
    intro v
    rw [hssmem', hssmem]
    by_cases hm : 0 < m
    · have hnEd : ∀ i, i < m → (s'.edge (s.E.length + i)).head =
          if i + 1 < m then s.nv + i + 1 else u := by
        intro i hi; rw [hnR i hi]
      have hT0 : u = (s.edge (s.UL.headD 0)).tail := by rw [hu, hc0head (hmj hm)]
      simp only [hm, ite_true]
      constructor
      · rintro (rfl | ⟨z, (⟨i, hi, rfl⟩ | hz), rfl⟩)
        · exact Or.inl ⟨0, hm, by omega⟩
        · rw [hnEd i hi]
          by_cases hi2 : i + 1 < m
          · rw [if_pos hi2]; exact Or.inl ⟨i + 1, hi2, by omega⟩
          · rw [if_neg hi2]; exact Or.inr (Or.inl hT0)
        · rw [hold_h z (hw.lt z (by simp [hz]))]
          exact Or.inr (Or.inr ⟨z, hz, rfl⟩)
      · rintro (⟨i, hi, rfl⟩ | rfl | ⟨z, hz, rfl⟩)
        · by_cases hi0 : i = 0
          · subst hi0; exact Or.inl rfl
          · refine Or.inr ⟨s.E.length + (i - 1), Or.inl ⟨i - 1, by omega, rfl⟩, ?_⟩
            rw [hnEd (i - 1) (by omega), if_pos (by omega)]; omega
        · refine Or.inr ⟨s.E.length + (m - 1), Or.inl ⟨m - 1, by omega, rfl⟩, ?_⟩
          rw [hnEd (m - 1) (by omega), if_neg (by omega), hT0]
        · refine Or.inr ⟨z, Or.inr hz, ?_⟩
          exact hold_h z (hw.lt z (by simp [hz]))
    · have hm0 : m = 0 := by omega
      simp only [hm, ite_false, hm0]
      simp only [Nat.not_lt_zero, false_and, exists_false, false_or]
      constructor
      · rintro (h1 | ⟨z, hz, rfl⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨z, hz, (hold_h z (hw.lt z (by simp [hz]))).symm⟩
      · rintro (h1 | ⟨z, hz, rfl⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨z, hz, hold_h z (hw.lt z (by simp [hz]))⟩
  have hURmap_h : s.UR.map (fun e => (s'.edge e).head) = s.UR.map (fun e => (s.edge e).head) := by
    apply List.map_congr_left
    intro e he
    exact hold_h e (hw.lt e (by simp [he]))
  have hURmap_t : s.UR.map (fun e => (s'.edge e).tail) = s.UR.map (fun e => (s.edge e).tail) := by
    apply List.map_congr_left
    intro e he
    exact hold_t e (hw.lt e (by simp [he]))
  have hmE_h : ((List.range y).map (fun i => s.E.length + m + 1 + i)).map (fun e => (s'.edge e).head) =
      (List.range y).map (fun i => if i + 1 < y then s.nv + m + i + 1 else told) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp, hmR i (List.mem_range.mp hi)]
  have hmE_t : ((List.range y).map (fun i => s.E.length + m + 1 + i)).map (fun e => (s'.edge e).tail) =
      (List.range y).map (fun i => s.nv + m + i) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp, hmR i (List.mem_range.mp hi)]
  have hurV : urV s' = (List.range y).map (fun i => s.nv + m + i) ++ urV s := by
    have hs : urV s = told :: s.UR.map (fun e => (s.edge e).head) := by simp [urV, htold]
    rw [hs]
    simp only [urV, hactive, hlamE, hUR', List.map_append, hmE_h, hURmap_h]
    by_cases hy : 0 < y
    · rw [if_pos hy, ← List.cons_append, blk_shift _ _ _ hy]
      simp
    · have : y = 0 := by omega
      subst this
      simp
  have hmemUL_old : ∀ z, z ∈ s.UL.take j → z ∈ s.UL := fun z hz => List.mem_of_mem_take hz
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hUL']; simp
  · intro z hz
    rw [hlen]
    simp only [List.mem_append] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · rw [hmemUL] at hz
      rcases hz with hz | rfl
      · have := hw.lt z (by simp [hmemUL_old z hz]); omega
      · omega
    · rw [hmemUR] at hz
      rcases hz with ⟨i, hi, rfl⟩ | hz
      · omega
      · have := hw.lt z (by simp [hz]); omega
    · rw [hLR'] at hz
      have := hw.lt z (by simp [hz]); omega
    · rw [hmemLL] at hz
      rcases hz with ⟨i, hi, rfl⟩ | hz
      · omega
      · have := hw.lt z (by simp [hz]); omega
  · intro r hr
    rw [hnv']
    rw [hE] at hr
    simp only [List.mem_append, faceNR, faceMR, faceLam, List.mem_cons, List.mem_map,
      List.mem_range] at hr
    rcases hr with hr | ⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · have := hw.vlt r hr; omega
    · constructor <;> dsimp only <;> first | omega | (split_ifs <;> omega)
    · constructor <;> dsimp only <;> first | omega | (split_ifs <;> omega)
    · constructor <;> dsimp only <;> first | omega | (split_ifs <;> omega)
  · intro z hz
    rw [hmemUL] at hz
    rcases hz with hz | rfl
    · rw [hold z (hw.lt z (by simp [hmemUL_old z hz]))]
      exact hw.ul z (hmemUL_old z hz)
    · rw [hlamE]
  · intro z hz
    rw [hLR'] at hz
    rw [hold z (hw.lt z (by simp [hz]))]
    exact hw.lr z hz
  · intro z hz
    rw [hmemUR] at hz
    rcases hz with ⟨i, hi, rfl⟩ | hz
    · rw [hmR i hi]
    · rw [hold z (hw.lt z (by simp [hz]))]
      exact hw.ur z hz
  · intro z hz
    rw [hmemLL] at hz
    rcases hz with ⟨i, hi, rfl⟩ | hz
    · rw [hnR i hi]
    · rw [hold z (hw.lt z (by simp [hz]))]
      exact hw.ll z hz
  · have hflat : ∀ t : KState, t.cycles.flatten = t.outerCycle ++ (t.faces.map faceCycle).flatten := by
      intro t; simp [cycles]
    have hsplit : ∀ (a : ℕ) (f : ℕ → ℕ), (s.UL.map f).count a =
        ((s.UL.take j).map f).count a + ((s.UL.drop j).map f).count a := by
      intro a f
      rw [← List.count_append, ← List.map_append, List.take_append_drop]
    have hperm : s'.cycles.flatten.Perm (s.cycles.flatten ++
        (List.range (2 * (m + 1 + y))).map (fun i => 2 * s.E.length + i)) := by
      apply List.perm_iff_count.mpr
      intro a
      rw [hflat s', hflat s]
      have c1 := cnt_ids s.E.length m a
      have c2 := cnt_ids (s.E.length + m + 1) y a
      simp only [outerCycle, hUL', hUR', hLR', hLL', hfa', List.map_append, List.flatten_append,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.count_append, faceCycle, List.map_reverse, List.count_reverse, hsplit,
        List.map_singleton, List.count_singleton, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.singleton_append, List.map_map, beq_iff_eq] at c1 c2 ⊢
      rw [cnt_range]
      split_ifs at c1 c2 ⊢ <;> omega
    rw [hlen]
    have h2 : List.range (2 * (s.E.length + m + 1 + y)) = List.range (2 * s.E.length) ++
        (List.range (2 * (m + 1 + y))).map (fun i => 2 * s.E.length + i) := by
      rw [← List.range_add]; congr 1; ring
    rw [h2]
    exact hperm.trans (hw.perm.append_right _)
  · rw [hnv']; have := h.nv2; omega
  · rw [hLR']; exact h.lrne
  · intro z hz hzl
    rw [hmemUR] at hz
    rw [hmemLL] at hzl
    rcases hz with ⟨i, hi, rfl⟩ | hz
    · rcases hzl with ⟨i', hi', h'⟩ | hzl
      · omega
      · have := hw.lt (s.E.length + m + 1 + i) (by simp [hzl]); omega
    · rcases hzl with ⟨i', hi', rfl⟩ | hzl
      · have := hw.lt (s.E.length + i') (by simp [hz]); omega
      · exact h.disj z hz hzl
  · intro f hf hmf hmem
    rw [hlen] at hf
    rw [hss] at hmem
    rcases hcases f hf with hf1 | ⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · rw [hold_h f hf1] at hmem
      rw [hold_m f hf1] at hmf
      have hlt := (hold_nv f hf1).2
      rcases hmem with ⟨i, hi, h2⟩ | hmem
      · omega
      · exact h.src_pres f hf1 hmf hmem
    · rw [hnR i hi] at hmf; simp at hmf
    · simp only [hlamE] at hmem
      by_cases hy : 0 < y
      · simp only [hy, ite_true] at hmem
        rcases hmem with ⟨i, hi, h2⟩ | hmem
        · omega
        · have := hw.ssV_lt _ hmem; omega
      · simp only [hy, ite_false] at hmem
        rcases hmem with ⟨i, hi, h2⟩ | hmem
        · omega
        · exact h.src_pres s.active (hw.lt s.active (by simp [hw.active_mem])) (hw.ul _ hw.active_mem)
            (htold ▸ hmem)
    · rw [hmR i hi] at hmf; simp at hmf
  · intro z hz
    rw [hmemLL] at hz
    rcases hz with ⟨i, hi, rfl⟩ | hz
    · rw [hnR i hi]
      dsimp only
      refine ⟨(hss _).mpr (Or.inl ⟨i, hi, rfl⟩), ?_⟩
      by_cases hi2 : i + 1 < m
      · rw [if_pos hi2]; exact (hss _).mpr (Or.inl ⟨i + 1, hi2, by omega⟩)
      · rw [if_neg hi2]; exact (hss _).mpr (Or.inr (hu_ss (by omega)))
    · rw [hold_t z (hw.lt z (by simp [hz])), hold_h z (hw.lt z (by simp [hz]))]
      obtain ⟨h1, h2⟩ := h.src_ll z hz
      exact ⟨(hss _).mpr (Or.inr h1), (hss _).mpr (Or.inr h2)⟩
  · intro f hf hmf hmem
    rw [hlen] at hf
    rw [hurV, List.mem_append] at hmem
    rcases hcases f hf with hf1 | ⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · rw [hold_t f hf1] at hmem
      rw [hold_m f hf1] at hmf
      have hlt := (hold_nv f hf1).1
      rcases hmem with hmem | hmem
      · simp only [List.mem_map, List.mem_range] at hmem
        obtain ⟨i, hi, h2⟩ := hmem; omega
      · exact h.snk_pres f hf1 hmf hmem
    · rw [hnR i hi] at hmf; simp at hmf
    · simp only [hlamE] at hmem
      rcases hmem with hmem | hmem
      · simp only [List.mem_map, List.mem_range] at hmem
        obtain ⟨i, hi, h2⟩ := hmem
        by_cases hm : 0 < m
        · simp only [hm, ite_true] at h2; omega
        · simp only [hm, ite_false] at h2; omega
      · by_cases hm : 0 < m
        · simp only [hm, ite_true] at hmem
          have := h.urV_lt _ hmem; omega
        · simp only [hm, ite_false] at hmem
          exact h.snk_pres c0 hc0lt hu_pres (hu ▸ hmem)
    · rw [hmR i hi] at hmf; simp at hmf
  · rw [hurV]
    refine List.nodup_append.mpr ⟨?_, h.ur_nodup, ?_⟩
    · exact List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
    · intro a ha b hb hab
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have := h.urV_lt _ hb; omega
  · rw [hUR', hurV, List.map_append, hmE_t, hURmap_t, h.ur_chain,
      List.dropLast_append_of_ne_nil (by simp [urV])]
  · intro v hv hvs
    rw [hurV, List.mem_append] at hv
    rw [hss] at hvs
    rcases hv with hv | hv
    · simp only [List.mem_map, List.mem_range] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      rcases hvs with ⟨i', hi', h2⟩ | hvs
      · omega
      · have := hw.ssV_lt _ hvs; omega
    · have := h.urV_lt _ hv
      rcases hvs with ⟨i', hi', h2⟩ | hvs
      · omega
      · exact h.ur_ss v hv hvs
  · exact (hss 0).mpr (Or.inr h.zero_ss)
  · intro j' x hx
    rw [hUL'] at hx
    have hlt : (s.UL.take j).length = j := by simp; omega
    by_cases hjj : j' < j
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hjj] at hx
      have hm0 : m = 0 := by
        by_contra hm
        have := hmj (by omega); omega
      have hLL0 : s'.LL = s.LL := by rw [hLL', hm0]; simp
      have hxUL : x ∈ s.UL := List.mem_of_getElem? hx
      rw [hold_t x (hw.lt x (by simp [hxUL])), hLL0]
      exact h.L0 j' x hx
    · rw [List.getElem?_append_right (by omega)] at hx
      obtain ⟨hj0, rfl⟩ : j' - (s.UL.take j).length = 0 ∧ s.E.length + m = x := by
        by_cases h0 : j' - (s.UL.take j).length = 0
        · rw [h0] at hx; simp at hx; exact ⟨h0, hx⟩
        · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [hn] at hx; simp at hx
      have hjj' : j' = j := by omega
      subst hjj'
      rw [hlamE]
      by_cases hm : 0 < m
      · have hLLne : s'.LL ≠ [] := by
          intro hnil
          have : s.E.length ∈ s'.LL := (hmemLL _).mpr (Or.inl ⟨0, hm, by omega⟩)
          rw [hnil] at this; simp at this
        have := h.nv2
        simp only [hm, ite_true]
        constructor
        · intro hh; omega
        · intro hh; exact absurd hh.2 hLLne
      · have hm0 : m = 0 := by omega
        have hLL0 : s'.LL = s.LL := by rw [hLL', hm0]; simp
        simp only [hm, ite_false, hLL0]
        rw [hu]
        exact h.L0 j' c0 hc0
  · rw [hactive, hlamE, hLR']
    by_cases hy : 0 < y
    · have hne : s'.UR ≠ [] := by
        intro hnil
        have : s.E.length + m + 1 + 0 ∈ s'.UR := (hmemUR _).mpr (Or.inl ⟨0, hy, rfl⟩)
        rw [hnil] at this; simp at this
      have := h.nv2
      simp only [hy, ite_true]
      constructor
      · intro hh; omega
      · intro hh; exact absurd hh.1 hne
    · have hy0 : y = 0 := by omega
      have hUR0 : s'.UR = s.UR := by rw [hUR', hy0]; simp
      simp only [hy, ite_false, hUR0]
      rw [htold] at *
      exact h.R1
  · intro i x hx
    have hlenUR : s'.UR.length = y + s.UR.length := by rw [hUR']; simp
    rw [hlenUR]
    rw [hUR'] at hx
    by_cases hi : i < y
    · rw [List.getElem?_append_left (by simpa using hi)] at hx
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hx
      subst hx
      rw [hmR i hi, hLR']
      dsimp only
      by_cases hi2 : i + 1 < y
      · rw [if_pos hi2]
        have := h.nv2
        constructor
        · intro hh; omega
        · intro hh; omega
      · rw [if_neg hi2]
        have hiy : i + 1 = y := by omega
        have hR1 := h.R1
        rw [← htold] at hR1
        rw [hR1]
        constructor
        · rintro ⟨hn, hl⟩
          exact ⟨by rw [List.length_eq_zero_iff.mpr hn]; omega, hl⟩
        · rintro ⟨hn, hl⟩
          exact ⟨List.length_eq_zero_iff.mp (by omega), hl⟩
    · rw [List.getElem?_append_right (by simpa using by omega)] at hx
      simp only [List.length_map, List.length_range] at hx
      rw [hold_h x (hw.lt x (by simp [List.mem_of_getElem? hx])), hLR']
      rw [h.R2 (i - y) x hx]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
