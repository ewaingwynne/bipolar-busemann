module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Basic

/-!
# KMSW procedure: dart walks on the vertex ids of a state

`KState.vt s d` / `KState.en s d` are the start and end vertex ids of the dart `d` (total functions through
`KState.edge`); `KState.Walk` is the inductive predicate "the darts of `l` are consecutive from `a` to `b`";
`KState.FW` is the forward-dart version for a list of edge ids.  Packet K1.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The vertex id at which the dart `d` starts (total version of `KState.dartVtx`). -/
def vt (s : KState) (d : ℕ) : ℕ := if d % 2 = 0 then (s.edge (d / 2)).tail else (s.edge (d / 2)).head

/-- The vertex id at which the dart `d` ends (the start of `d xor 1`). -/
def en (s : KState) (d : ℕ) : ℕ := if d % 2 = 0 then (s.edge (d / 2)).head else (s.edge (d / 2)).tail

theorem vt_fwd (s : KState) (e : ℕ) : s.vt (2 * e) = (s.edge e).tail := by simp [vt]
theorem en_fwd (s : KState) (e : ℕ) : s.en (2 * e) = (s.edge e).head := by simp [en]
theorem vt_bwd (s : KState) (e : ℕ) : s.vt (2 * e + 1) = (s.edge e).head := by
  have h : (2 * e + 1) / 2 = e := by omega
  simp [vt, Nat.add_mod, h]
theorem en_bwd (s : KState) (e : ℕ) : s.en (2 * e + 1) = (s.edge e).tail := by
  have h : (2 * e + 1) / 2 = e := by omega
  simp [en, Nat.add_mod, h]

/-- `l` is a walk of darts from the vertex id `a` to the vertex id `b`. -/
inductive Walk (s : KState) : ℕ → List ℕ → ℕ → Prop
  | nil (a : ℕ) : Walk s a [] a
  | cons {a b d : ℕ} {l : List ℕ} : s.vt d = a → Walk s (s.en d) l b → Walk s a (d :: l) b

/-- The list of edges `l` is a forward path from `a` to `b`. -/
def FW (s : KState) (a : ℕ) (l : List ℕ) (b : ℕ) : Prop := Walk s a (l.map (2 * ·)) b

theorem Walk.append {s : KState} {a c b : ℕ} {l₁ l₂ : List ℕ} (h₁ : Walk s a l₁ c) (h₂ : Walk s c l₂ b) :
    Walk s a (l₁ ++ l₂) b := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hv _ ih => exact Walk.cons hv (ih h₂)

theorem Walk.append_iff {s : KState} {a b : ℕ} {l₁ l₂ : List ℕ} :
    Walk s a (l₁ ++ l₂) b ↔ ∃ c, Walk s a l₁ c ∧ Walk s c l₂ b := by
  constructor
  · intro h
    induction l₁ generalizing a with
    | nil => exact ⟨a, Walk.nil a, by simpa using h⟩
    | cons d l ih =>
      cases h with
      | cons hv h' =>
        obtain ⟨c, h1, h2⟩ := ih h'
        exact ⟨c, Walk.cons hv h1, h2⟩
  · rintro ⟨c, h1, h2⟩
    exact h1.append h2

theorem Walk.nil_iff {s : KState} {a b : ℕ} : Walk s a [] b ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact Walk.nil _

theorem Walk.cons_iff {s : KState} {a b d : ℕ} {l : List ℕ} :
    Walk s a (d :: l) b ↔ s.vt d = a ∧ Walk s (s.en d) l b := by
  constructor
  · intro h; cases h with | cons hv h' => exact ⟨hv, h'⟩
  · rintro ⟨hv, h⟩; exact Walk.cons hv h

theorem FW_nil_iff {s : KState} {a b : ℕ} : s.FW a [] b ↔ a = b := by
  simp [FW, Walk.nil_iff]

theorem FW_cons_iff {s : KState} {a b e : ℕ} {l : List ℕ} :
    s.FW a (e :: l) b ↔ (s.edge e).tail = a ∧ s.FW (s.edge e).head l b := by
  simp [FW, Walk.cons_iff, vt_fwd, en_fwd]

theorem FW_append_iff {s : KState} {a b : ℕ} {l₁ l₂ : List ℕ} :
    s.FW a (l₁ ++ l₂) b ↔ ∃ c, s.FW a l₁ c ∧ s.FW c l₂ b := by
  simp [FW, Walk.append_iff]

theorem FW_singleton_iff {s : KState} {a b e : ℕ} :
    s.FW a [e] b ↔ (s.edge e).tail = a ∧ (s.edge e).head = b := by
  simp [FW_cons_iff, FW_nil_iff]

theorem Walk.vt_head {s : KState} {a b d : ℕ} {l : List ℕ} (h : Walk s a (d :: l) b) : s.vt d = a := by
  cases h with | cons hv _ => exact hv

theorem Walk.step {s : KState} {a b : ℕ} {l : List ℕ} (h : Walk s a l b) :
    ∀ i (hi : i + 1 < l.length), s.vt l[i + 1] = s.en l[i] := by
  induction h with
  | nil => intro i hi; simp at hi
  | @cons a b d l hv h' ih =>
    intro i hi
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons d' l' => exact h'.vt_head
    | succ i => exact ih i (by simpa using hi)

theorem Walk.end_last {s : KState} {a b : ℕ} {l : List ℕ} (h : Walk s a l b) (hl : l ≠ []) :
    s.en (l.getLast hl) = b := by
  induction h with
  | nil => exact absurd rfl hl
  | @cons a b d l hv h' ih =>
    cases l with
    | nil => cases h'; simp
    | cons d' l' => simpa using ih (by simp)

/-- In a closed walk, the dart after `l[i]` (cyclically) starts where `l[i]` ends. -/
theorem Walk.succ_closed {s : KState} {a : ℕ} {l : List ℕ} (h : Walk s a l a) {i : ℕ}
    (hi : i < l.length) :
    s.vt (l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) = s.en l[i] := by
  by_cases h1 : i + 1 < l.length
  · simp only [Nat.mod_eq_of_lt h1]; exact h.step i h1
  · have hi' : i + 1 = l.length := by omega
    simp only [hi', Nat.mod_self]
    have hne : l ≠ [] := by intro h0; simp [h0] at hi
    cases l with
    | nil => exact absurd rfl hne
    | cons d l' =>
      have h0 := h.vt_head
      have hl := h.end_last hne
      have : (d :: l')[i] = (d :: l').getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      simp only [List.getElem_cons_zero]
      rw [h0, this, hl]

/-- A forward path read backwards is a walk of the reversed darts. -/
theorem Walk.fwd_to_bwd {s : KState} {a b : ℕ} {l : List ℕ} (h : s.FW a l b) :
    Walk s b (l.reverse.map (2 * · + 1)) a := by
  induction l generalizing a with
  | nil => rw [FW_nil_iff] at h; subst h; exact Walk.nil _
  | cons e l ih =>
    rw [FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    have := ih h2
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact Walk.append this (Walk.cons (vt_bwd s e) (by rw [en_bwd, h1]; exact Walk.nil _))

/-- Congruence: a list of darts is a walk in `s'` iff in `s`, when `vt`, `en` agree on its darts. -/
theorem Walk.congr {s s' : KState} {l : List ℕ} (h : ∀ d ∈ l, s'.vt d = s.vt d ∧ s'.en d = s.en d)
    {a b : ℕ} : Walk s' a l b ↔ Walk s a l b := by
  induction l generalizing a with
  | nil => simp [Walk.nil_iff]
  | cons d l ih =>
    rw [Walk.cons_iff, Walk.cons_iff, (h d (by simp)).1, (h d (by simp)).2,
      ih (fun d' hd' => h d' (by simp [hd']))]

theorem FW.congr {s s' : KState} {l : List ℕ}
    (h : ∀ e ∈ l, (s'.edge e).tail = (s.edge e).tail ∧ (s'.edge e).head = (s.edge e).head)
    {a b : ℕ} : s'.FW a l b ↔ s.FW a l b := by
  unfold FW
  apply Walk.congr
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  simp [vt_fwd, en_fwd, h e he]

/-- Walks along a chain of darts given by consecutivity at indices. -/
theorem Walk.of_chain {s : KState} (l : List ℕ) (a b : ℕ) (h0 : l = [] → a = b)
    (hh : ∀ h : 0 < l.length, s.vt l[0] = a)
    (hm : ∀ i (h : i + 1 < l.length), s.vt l[i + 1] = s.en l[i])
    (hl : ∀ h : 0 < l.length, s.en l[l.length - 1] = b) : Walk s a l b := by
  induction l generalizing a with
  | nil => exact (h0 rfl) ▸ Walk.nil _
  | cons d l ih =>
    refine Walk.cons (hh (by simp)) ?_
    refine ih _ ?_ ?_ ?_ ?_
    · intro hn; subst hn; simpa using (hl (by simp))
    · intro hpos; simpa using hm 0 (by simpa using hpos)
    · intro i hi
      have := hm (i + 1) (by simpa using hi)
      simpa only [List.getElem_cons_succ] using this
    · intro hpos
      obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
      have := hl (by simp)
      simpa [hn] using this

end KState

end BipolarBusemann

end
