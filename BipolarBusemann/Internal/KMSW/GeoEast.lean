module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Walk
public import BipolarBusemann.Internal.KMSW.Reach

/-!
# KMSW procedure: the geometric invariant `Geo` (definition, initial state, `stepEast`)

`Geo s` records, for a reachable state `s`: the four boundary lists are forward paths of the vertex ids
(`UL` then `UR` from `a0` to `t2`, `LL` then `LR` from `a0` to `t2`), each recorded face is a closed
walk, missing edges are on `UR ∪ LL`, every vertex id is used, and the Euler count.  Packet K1/K3.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The geometric invariant of reachable states (see the module docstring). -/
structure Geo (s : KState) : Prop where
  ex : ∃ a0 t1 t2 b, s.FW a0 s.UL t1 ∧ s.FW t1 s.UR t2 ∧ s.FW a0 s.LL b ∧ s.FW b s.LR t2
  faces : ∀ rl ∈ s.faces, ∃ a t, s.FW a rl.1 t ∧ s.FW a rl.2 t
  faceNe : ∀ rl ∈ s.faces, rl.1 ≠ []
  miss : ∀ e < s.E.length, (s.edge e).missing = true → e ∈ s.UR ∨ e ∈ s.LL
  surj : ∀ v < s.nv, ∃ e < s.E.length, (s.edge e).tail = v ∨ (s.edge e).head = v
  count : s.nv + s.faces.length + 1 = s.E.length + 2

theorem Geo.init : Geo KState.init := by
  refine ⟨⟨0, 1, 1, 0, ?_, ?_, ?_, ?_⟩, by simp [KState.init], by simp [KState.init], ?_, ?_, ?_⟩
  · simp [FW_singleton_iff, KState.init, edge_def]
  · simp [FW_nil_iff, KState.init]
  · simp [FW_nil_iff, KState.init]
  · simp [FW_singleton_iff, KState.init, edge_def]
  · intro e he hm
    simp [KState.init, edge_def] at he hm
    subst he; simp at hm
  · intro v hv
    refine ⟨0, by simp [KState.init], ?_⟩
    simp only [KState.init] at hv
    interval_cases v <;> simp [edge_def, KState.init]
  · simp [KState.init]

/-- Face ids of a well-formed state are valid edge ids. -/
theorem WfP.face_lt {s : KState} (h : WfP s) {rl : List ℕ × List ℕ} (hrl : rl ∈ s.faces) :
    ∀ e ∈ rl.1 ++ rl.2, e < s.E.length := by
  intro e he
  have hmem : ∀ d ∈ faceCycle rl, d < 2 * s.E.length := by
    intro d hd
    have : d ∈ s.cycles.flatten := by
      simp only [cycles, List.flatten_cons, List.mem_append, List.mem_flatten, List.mem_map]
      exact Or.inr ⟨faceCycle rl, ⟨rl, hrl, rfl⟩, hd⟩
    simpa using h.perm.mem_iff.mp this
  rcases List.mem_append.mp he with he | he
  · have := hmem (2 * e) (by simp [faceCycle, he])
    omega
  · have := hmem (2 * e + 1) (by simp [faceCycle, he])
    omega

theorem WfP.ul_lt {s : KState} (h : WfP s) : ∀ e ∈ s.UL, e < s.E.length :=
  fun e he => h.lt e (by simp [he])
theorem WfP.ur_lt {s : KState} (h : WfP s) : ∀ e ∈ s.UR, e < s.E.length :=
  fun e he => h.lt e (by simp [he])
theorem WfP.lr_lt {s : KState} (h : WfP s) : ∀ e ∈ s.LR, e < s.E.length :=
  fun e he => h.lt e (by simp [he])
theorem WfP.ll_lt {s : KState} (h : WfP s) : ∀ e ∈ s.LL, e < s.E.length :=
  fun e he => h.lt e (by simp [he])

/-- The end of a forward path is the head of its last edge; for `UL` this is the head of the active edge. -/
theorem FW.head_last {s : KState} {a b : ℕ} {l : List ℕ} (h : s.FW a l b) (hl : l ≠ []) :
    (s.edge (l.getLast hl)).head = b := by
  have := Walk.end_last h (l := l.map (2 * ·)) (by simpa using hl)
  have hlast : (l.map (2 * ·)).getLast (by simpa using hl) = 2 * l.getLast hl := by
    rw [List.getLast_map]
  rw [hlast, en_fwd] at this
  exact this

theorem FW.head_active {s : KState} {a b : ℕ} (hne : s.UL ≠ []) (h : s.FW a s.UL b) :
    (s.edge s.active).head = b := by
  have : s.active = s.UL.getLast hne := by
    unfold active; rw [List.getLast?_eq_getLast_of_ne_nil hne]; simp
  rw [this]; exact h.head_last hne

/-- Edge records of `stepEast` in case (a): tails and heads are unchanged, only `missing` changes. -/
theorem stepEast_cons_edge {s : KState} (hw : WfP s) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') :
    (∀ f, (s.stepEast.edge f).tail = (s.edge f).tail ∧ (s.stepEast.edge f).head = (s.edge f).head) ∧
    (∀ f, f ≠ e → (s.stepEast.edge f).missing = (s.edge f).missing) ∧
    s.stepEast.E.length = s.E.length ∧ (s.stepEast.edge e).missing = false := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
  have helt : e < s.E.length := hw.lt e (by simp [hUR])
  have ed : ∀ f, s.stepEast.edge f =
      if f = e then { s.edge f with missing := false } else s.edge f := by
    intro f
    rw [edge_of_E_eq s s.stepEast hE f]
    by_cases hfe : f = e
    · subst hfe; simp [helt]
    · simp [Ne.symm hfe, hfe]
  refine ⟨fun f => ?_, fun f hf => ?_, by simp [hE], by simp [ed]⟩
  · rw [ed]; split_ifs <;> exact ⟨rfl, rfl⟩
  · rw [ed]; simp [hf]

theorem Geo.stepEast_cons {s : KState} (hi : Inv s) (hg : Geo s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : Geo s.stepEast := by
  have hw := hi.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
  obtain ⟨hth, hmiss, hlen, hem⟩ := stepEast_cons_edge hw hUR
  obtain ⟨a0, t1, t2, b, h1, h2, h3, h4⟩ := hg.ex
  rw [hUR] at h2
  rw [FW_cons_iff] at h2
  obtain ⟨h2a, h2b⟩ := h2
  have hcongr : ∀ {l : List ℕ} {a b : ℕ}, s.stepEast.FW a l b ↔ s.FW a l b := by
    intro l a b
    exact FW.congr (fun e _ => hth e)
  refine ⟨⟨a0, (s.edge e).head, t2, b, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hUL, FW_append_iff]
    exact ⟨t1, hcongr.mpr h1, by rw [FW_singleton_iff, (hth e).1, (hth e).2]; exact ⟨h2a, rfl⟩⟩
  · rw [hUR']; exact hcongr.mpr h2b
  · rw [hLL]; exact hcongr.mpr h3
  · rw [hLR]; exact hcongr.mpr h4
  · intro rl hrl
    rw [hfa] at hrl
    obtain ⟨a, t, ha, hb⟩ := hg.faces rl hrl
    have hlt := hw.face_lt hrl
    exact ⟨a, t, (FW.congr (fun f hf => hth f)).mpr ha, (FW.congr (fun f hf => hth f)).mpr hb⟩
  · intro rl hrl; rw [hfa] at hrl; exact hg.faceNe rl hrl
  · intro f hf hm
    rw [hlen] at hf
    have hfe : f ≠ e := by
      rintro rfl
      rw [hem] at hm; exact absurd hm (by simp)
    rw [hmiss f hfe] at hm
    rcases hg.miss f hf hm with h | h
    · rw [hUR] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd h hfe
      · left; rw [hUR']; exact h
    · right; rw [hLL]; exact h
  · intro v hv
    rw [hnv] at hv
    obtain ⟨f, hf, hfv⟩ := hg.surj v hv
    exact ⟨f, by rw [hlen]; exact hf, by rw [(hth f).1, (hth f).2]; exact hfv⟩
  · rw [hnv, hfa, hlen]; exact hg.count

theorem Geo.stepEast_nil {s : KState} (hi : Inv s) (hg : Geo s) (hUR : s.UR = []) :
    Geo s.stepEast := by
  have hw := hi.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
  have hold : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := by
    intro f hf
    simp [edge_def, hE, List.getElem?_append_left hf]
  have hnew : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    simp [edge_def, hE]
  have hlen : s.stepEast.E.length = s.E.length + 1 := by simp [hE]
  obtain ⟨a0, t1, t2, b, h1, h2, h3, h4⟩ := hg.ex
  rw [hUR, FW_nil_iff] at h2
  subst h2
  have htold : (s.edge s.active).head = t1 := FW.head_active hw.ne h1
  have hcongr : ∀ {l : List ℕ} {a b : ℕ}, (∀ e ∈ l, e < s.E.length) →
      (s.stepEast.FW a l b ↔ s.FW a l b) := by
    intro l a b hl
    exact FW.congr (fun e he => by rw [hold e (hl e he)]; exact ⟨rfl, rfl⟩)
  refine ⟨⟨a0, s.nv, s.nv, b, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hUL, FW_append_iff]
    refine ⟨t1, (hcongr hw.ul_lt).mpr h1, ?_⟩
    rw [FW_singleton_iff, hnew]; exact ⟨htold, rfl⟩
  · rw [hUR']; exact FW_nil_iff.mpr rfl
  · rw [hLL]; exact (hcongr hw.ll_lt).mpr h3
  · rw [hLR, FW_append_iff]
    refine ⟨t1, (hcongr hw.lr_lt).mpr h4, ?_⟩
    rw [FW_singleton_iff, hnew]; exact ⟨htold, rfl⟩
  · intro rl hrl
    rw [hfa] at hrl
    obtain ⟨a, t, ha, hb⟩ := hg.faces rl hrl
    have hlt := hw.face_lt hrl
    exact ⟨a, t, (hcongr (fun e he => hlt e (by simp [he]))).mpr ha,
      (hcongr (fun e he => hlt e (by simp [he]))).mpr hb⟩
  · intro rl hrl; rw [hfa] at hrl; exact hg.faceNe rl hrl
  · intro f hf hm
    rw [hlen] at hf
    by_cases hfl : f < s.E.length
    · rw [hold f hfl] at hm
      rcases hg.miss f hfl hm with h | h
      · rw [hUR] at h; simp at h
      · right; rw [hLL]; exact h
    · have : f = s.E.length := by omega
      subst this; rw [hnew] at hm; simp at hm
  · intro v hv
    rw [hnv] at hv
    by_cases hvl : v < s.nv
    · obtain ⟨f, hf, hfv⟩ := hg.surj v hvl
      exact ⟨f, by omega, by rw [hold f hf]; exact hfv⟩
    · have : v = s.nv := by omega
      subst this
      exact ⟨s.E.length, by omega, Or.inr (by rw [hnew])⟩
  · rw [hnv, hfa, hlen]; have := hg.count; omega

end KState

end BipolarBusemann

end
