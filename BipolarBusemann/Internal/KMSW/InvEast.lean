module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Inv

/-!
# KMSW procedure: preservation of `Inv` under `stepEast`
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem stepEast_cons_fields (s : KState) (e : ℕ) (UR' : List ℕ) (hUR : s.UR = e :: UR') :
    s.stepEast.E = s.E.set e { s.edge e with missing := false } ∧ s.stepEast.UL = s.UL ++ [e] ∧
      s.stepEast.UR = UR' ∧ s.stepEast.LR = s.LR ∧ s.stepEast.LL = s.LL ∧
      s.stepEast.nv = s.nv ∧ s.stepEast.faces = s.faces := by
  simp [stepEast, hUR]

theorem stepEast_nil_fields (s : KState) (hUR : s.UR = []) :
    s.stepEast.E = s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩] ∧
      s.stepEast.UL = s.UL ++ [s.E.length] ∧ s.stepEast.UR = [] ∧
      s.stepEast.LR = s.LR ++ [s.E.length] ∧ s.stepEast.LL = s.LL ∧
      s.stepEast.nv = s.nv + 1 ∧ s.stepEast.faces = s.faces := by
  simp [stepEast, hUR]

theorem edge_of_E_eq {e : ℕ} {r : ERec} (s s' : KState) (h : s'.E = s.E.set e r) (f : ℕ) :
    s'.edge f = if e = f then (if e < s.E.length then r else s.edge f) else s.edge f := by
  simp only [edge_def, h, List.getElem?_set]
  split_ifs <;> simp_all

/-- Counting-based permutation tactic for the dart lists. -/
theorem perm_of_count {l₁ l₂ : List ℕ} (h : ∀ a, l₁.count a = l₂.count a) : l₁.Perm l₂ :=
  List.perm_iff_count.mpr h

theorem Inv.stepEast_cons {s : KState} (h : Inv s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : Inv (s.stepEast) := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
  generalize s.stepEast = s' at hE hUL hUR' hLR hLL hnv hfa ⊢
  have hw := h.wf
  have heU : e ∈ s.UR := by simp [hUR]
  have helt : e < s.E.length := hw.lt e (by simp [heU])
  have hmiss : (s.edge e).missing = true := hw.ur e heU
  have hurV : urV s = (s.edge s.active).head :: (s.edge e).head ::
      UR'.map (fun e => (s.edge e).head) := by simp [urV, hUR]
  have hnd := h.ur_nodup
  rw [hurV] at hnd
  have hchain := h.ur_chain
  rw [hUR, hurV] at hchain
  simp only [List.map_cons] at hchain
  have hUR'ne : (s.edge e).head :: UR'.map (fun e => (s.edge e).head) ≠ [] := by simp
  rw [List.dropLast_cons_of_ne_nil hUR'ne] at hchain
  obtain ⟨htail, hchain'⟩ := List.cons.inj hchain
  have hUL0 : s.UL ≠ [] := hw.ne
  have ed : ∀ f, s'.edge f = if f = e then { s.edge f with missing := false } else s.edge f := by
    intro f
    rw [edge_of_E_eq s s' hE f]
    by_cases hfe : f = e
    · subst hfe; simp [helt]
    · simp [Ne.symm hfe, hfe]
  have edt : ∀ f, (s'.edge f).tail = (s.edge f).tail := by
    intro f; rw [ed]; split_ifs <;> rfl
  have edh : ∀ f, (s'.edge f).head = (s.edge f).head := by
    intro f; rw [ed]; split_ifs <;> rfl
  have hpres : ∀ f, f ≠ e → (s'.edge f).missing = (s.edge f).missing := by
    intro f hf; rw [ed]; simp [hf]
  have hactive : s'.active = e := by simp [active, hUL]
  have hlen : s'.E.length = s.E.length := by simp [hE]
  have hss : ssV s' = ssV s := by
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hUL0
    simp [ssV, edt, edh, hl, hUL, hLL]
  have hur : urV s' = (s.edge e).head :: UR'.map (fun e => (s.edge e).head) := by
    simp [urV, hactive, edh, hUR']
  have hsub : ∀ v ∈ urV s', v ∈ urV s := by
    intro v hv; rw [hur] at hv; rw [hurV]; exact List.mem_cons_of_mem _ hv
  have hold : ∀ v ∈ urV s, v ∉ ssV s := h.ur_ss
  have htold0 : (s.edge s.active).head ≠ 0 := by
    intro h0
    exact h.ur_ss _ (by simp [urV]) (h0 ▸ h.zero_ss)
  have heUR'nd : e ∉ UR' := by
    have := hw.ur_nodup; rw [hUR] at this; exact (List.nodup_cons.mp this).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hUL]
  · intro x hx
    rw [hlen]
    apply hw.lt
    simp only [hUL, hUR', hLR, hLL, List.mem_append, List.mem_singleton] at hx
    simp only [List.mem_append]
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr (hx ▸ heU)))
    · exact Or.inl (Or.inl (Or.inr (by simp [hUR, hx])))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · intro r hr
    rw [hnv]
    rw [hE] at hr
    rcases List.mem_or_eq_of_mem_set hr with hr | rfl
    · exact hw.vlt r hr
    · exact hw.edge_lt helt
  · intro x hx
    simp only [hUL, List.mem_append, List.mem_singleton] at hx
    rw [ed]
    rcases hx with hx | rfl
    · by_cases hxe : x = e
      · subst hxe; simp
      · simp [hxe, hw.ul x hx]
    · simp
  · intro x hx
    rw [hLR] at hx
    rw [ed]
    have := hw.lr x hx
    by_cases hxe : x = e
    · subst hxe; rw [hmiss] at this; exact absurd this (by simp)
    · simp [hxe, this]
  · intro x hx
    rw [hUR'] at hx
    have hxe : x ≠ e := fun hh => heUR'nd (hh ▸ hx)
    rw [hpres x hxe]
    exact hw.ur x (by simp [hUR, hx])
  · intro x hx
    rw [hLL] at hx
    have hxe : x ≠ e := fun hh => h.disj e heU (hh ▸ hx)
    rw [hpres x hxe]
    exact hw.ll x hx
  · have hperm : s'.cycles.flatten.Perm s.cycles.flatten := by
      apply List.perm_iff_count.mpr
      intro a
      simp only [cycles, List.flatten_cons, hfa, outerCycle, hUL, hUR', hLR, hLL, hUR,
        List.map_append, List.map_cons, List.count_append, List.count_cons, List.map_nil,
        List.count_nil]
      omega
    rw [hlen]
    exact hperm.trans hw.perm
  · rw [hnv]; exact h.nv2
  · rw [hLR]; exact h.lrne
  · intro x hx; rw [hUR'] at hx; rw [hLL]; exact h.disj x (by simp [hUR, hx])
  · intro x hx hmx
    rw [hlen] at hx
    rw [hss, edh]
    by_cases hxe : x = e
    · rw [hxe]
      exact h.ur_ss _ (by simp [hurV])
    · rw [hpres x hxe] at hmx
      exact h.src_pres x hx hmx
  · intro x hx
    rw [hLL] at hx
    rw [hss, edt, edh]
    exact h.src_ll x hx
  · intro x hx hmx
    rw [hlen] at hx
    rw [hur, edt]
    by_cases hxe : x = e
    · rw [hxe, htail]
      exact (List.nodup_cons.mp hnd).1
    · rw [hpres x hxe] at hmx
      intro hh
      exact h.snk_pres x hx hmx (hsub _ (by rw [hur]; exact hh))
  · rw [hur]; exact (List.nodup_cons.mp hnd).2
  · rw [hur, hUR']
    simp only [edt]
    rw [← hchain']
  · intro v hv; rw [hss]; exact hold v (hsub v hv)
  · rw [hss]; exact h.zero_ss
  · intro j x hj
    rw [hUL] at hj
    rw [edt, hLL]
    by_cases hjl : j < s.UL.length
    · rw [List.getElem?_append_left hjl] at hj
      exact h.L0 j x hj
    · rw [List.getElem?_append_right (not_lt.mp hjl)] at hj
      have hpos : 0 < s.UL.length := List.length_pos_iff.mpr hUL0
      by_cases hj0 : j - s.UL.length = 0
      · rw [hj0] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        rw [htail]
        constructor
        · intro hh; exact absurd hh htold0
        · intro hh; omega
      · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        rw [hn] at hj
        simp at hj
  · rw [hactive, edh, hUR', hLR]
    have := h.R2 0 e (by simp [hUR])
    rw [this]
    simp [hUR, List.length_eq_zero_iff]
  · intro i x hi
    rw [hUR'] at hi
    rw [edh, hUR', hLR]
    have := h.R2 (i + 1) x (by simp [hUR, hi])
    rw [this]
    simp [hUR]

theorem Inv.stepEast_nil {s : KState} (h : Inv s) (hUR : s.UR = []) : Inv (s.stepEast) := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
  generalize s.stepEast = s' at hE hUL hUR' hLR hLL hnv hfa ⊢
  have hw := h.wf
  have hUL0 : s.UL ≠ [] := hw.ne
  have hold : ∀ f, f < s.E.length → s'.edge f = s.edge f := by
    intro f hf
    simp [edge_def, hE, List.getElem?_append_left hf]
  have hnew : s'.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    simp [edge_def, hE]
  have hlen : s'.E.length = s.E.length + 1 := by simp [hE]
  have hact : s'.active = s.E.length := by simp [active, hUL]
  have htold : (s.edge s.active).head < s.nv :=
    (hw.edge_lt (hw.lt s.active (by simp [hw.active_mem]))).2
  have hss : ssV s' = ssV s := by
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hUL0
    have ha : a < s.E.length := hw.lt a (by simp [hl])
    simp only [ssV, hUL, hLL, hl, List.cons_append, List.headD_cons, hold a ha]
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [hold x (hw.lt x (by simp [hx]))]
  have hur : urV s' = [s.nv] := by
    simp [urV, hact, hnew, hUR']
  have htold0 : (s.edge s.active).head ≠ 0 := by
    intro h0
    exact h.ur_ss _ (by simp [urV]) (h0 ▸ h.zero_ss)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hUL]
  · intro x hx
    rw [hlen]
    simp only [hUL, hUR', hLR, hLL, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hx
    have := hw.lt x
    simp only [List.mem_append] at this
    rcases hx with ((hx | hx) | hx | hx) | hx
    · have := this (Or.inl (Or.inl (Or.inl hx))); omega
    · omega
    · have := this (Or.inl (Or.inr hx)); omega
    · omega
    · have := this (Or.inr hx); omega
  · intro r hr
    rw [hnv]
    rw [hE] at hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have := hw.vlt r hr; omega
    · exact ⟨by simp; omega, by simp⟩
  · intro x hx
    simp only [hUL, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rw [hold x (hw.lt x (by simp [hx]))]; exact hw.ul x hx
    · rw [hnew]
  · intro x hx
    simp only [hLR, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rw [hold x (hw.lt x (by simp [hx]))]; exact hw.lr x hx
    · rw [hnew]
  · intro x hx; simp [hUR'] at hx
  · intro x hx
    rw [hLL] at hx
    rw [hold x (hw.lt x (by simp [hx]))]; exact hw.ll x hx
  · have hperm : s'.cycles.flatten.Perm (s.cycles.flatten ++ [2 * s.E.length, 2 * s.E.length + 1]) := by
      apply List.perm_iff_count.mpr
      intro a
      simp only [cycles, List.flatten_cons, hfa, outerCycle, hUL, hUR', hLR, hLL,
        List.map_append, List.map_cons, List.count_append, List.count_cons, List.map_nil,
        List.count_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.count_reverse, hUR]
      split_ifs <;> omega
    rw [hlen]
    have h2 : List.range (2 * (s.E.length + 1)) =
        List.range (2 * s.E.length) ++ [2 * s.E.length, 2 * s.E.length + 1] := by
      rw [show 2 * (s.E.length + 1) = 2 * s.E.length + 1 + 1 by ring, List.range_succ, List.range_succ]
      simp
    rw [h2]
    exact hperm.trans (hw.perm.append_right _)
  · rw [hnv]; have := h.nv2; omega
  · rw [hLR]; simp
  · intro x hx; simp [hUR'] at hx
  · intro x hx hm
    rw [hlen] at hx
    rw [hss]
    by_cases hxl : x < s.E.length
    · rw [hold x hxl] at hm ⊢
      exact h.src_pres x hxl hm
    · have hx2 : x = s.E.length := by omega
      rw [hx2, hnew]
      exact fun hh => lt_irrefl _ (hw.ssV_lt _ hh)
  · intro x hx
    rw [hLL] at hx
    have hxl := hw.lt x (by simp [hx])
    rw [hold x hxl, hss]
    exact h.src_ll x hx
  · intro x hx hm
    rw [hlen] at hx
    rw [hur]
    by_cases hxl : x < s.E.length
    · rw [hold x hxl]
      have := (hw.edge_lt hxl).1
      simp only [List.mem_singleton]
      omega
    · have hx2 : x = s.E.length := by omega
      rw [hx2, hnew]
      simp only [List.mem_singleton]
      omega
  · rw [hur]; simp
  · rw [hUR', hur]; simp
  · intro v hv
    rw [hur] at hv
    simp only [List.mem_singleton] at hv
    rw [hss, hv]
    exact fun hh => lt_irrefl _ (hw.ssV_lt _ hh)
  · rw [hss]; exact h.zero_ss
  · intro j x hj
    rw [hUL] at hj
    rw [hLL]
    by_cases hjl : j < s.UL.length
    · rw [List.getElem?_append_left hjl] at hj
      have hxl : x < s.E.length := hw.lt x (by simp [List.mem_of_getElem? hj])
      rw [hold x hxl]
      exact h.L0 j x hj
    · rw [List.getElem?_append_right (not_lt.mp hjl)] at hj
      have hpos : 0 < s.UL.length := List.length_pos_iff.mpr hUL0
      by_cases hj0 : j - s.UL.length = 0
      · rw [hj0] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        rw [hnew]
        constructor
        · intro hh; exact absurd hh htold0
        · intro hh; omega
      · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        rw [hn] at hj
        simp at hj
  · rw [hact, hnew, hUR', hLR]
    have := h.nv2
    have := h.lrne
    constructor
    · intro hh; simp at hh; omega
    · intro hh
      exact absurd (by simpa using hh.2) h.lrne
  · intro i x hi; simp [hUR'] at hi
