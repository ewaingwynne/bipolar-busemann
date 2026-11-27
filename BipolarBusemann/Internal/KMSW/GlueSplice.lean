module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GlueChain

/-!
# Splicing a cycle into a permutation (packet K4b)

Generic permutation combinatorics for `glue`: given a permutation `φ` of `D`, a cycle list `P ++ C ++ S`
of `φ`, and a permutation `ρ` of `D ⊕ Y` that is a cycle along `[inl c] ++ F ++ [inl q] ++ B` (`c = head C`,
`q = head S`) and fixes everything else, the permutation `π = ρ ∘ (φ ⊕ id)` is a cycle along
`P ++ F ++ S` (the face is cut open and the new darts `F` are inserted) and along `C ++ B` (the new face),
and it still moves along every other `φ`-cycle.  The pendant version has no `C`, `B`.
-/

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D Y : Type*}

theorem pi_inl (φ : Equiv.Perm D) (ρ : Equiv.Perm (D ⊕ Y)) (x : D) :
    (ρ * Equiv.sumCongr φ (Equiv.refl Y)) (Sum.inl x) = ρ (Sum.inl (φ x)) := rfl

theorem pi_inr (φ : Equiv.Perm D) (ρ : Equiv.Perm (D ⊕ Y)) (y : Y) :
    (ρ * Equiv.sumCongr φ (Equiv.refl Y)) (Sum.inr y) = ρ (Sum.inr y) := rfl

/-- The pieces of a cycle along `[inl c] ++ F ++ [inl q] ++ B`. -/
theorem rho_facts {ρ : Equiv.Perm (D ⊕ Y)} {c q : D} {F B : List Y}
    (h : CycChain ρ ([Sum.inl c] ++ F.map Sum.inr ++ [Sum.inl q] ++ B.map Sum.inr)) :
    (∀ y ∈ F.head?, ρ (Sum.inl c) = Sum.inr y) ∧ F.IsChain (fun a b => ρ (Sum.inr a) = Sum.inr b) ∧
    (∀ x ∈ F.getLast?, ρ (Sum.inr x) = Sum.inl q) ∧
    (∀ y ∈ B.head?, ρ (Sum.inl q) = Sum.inr y) ∧ B.IsChain (fun a b => ρ (Sum.inr a) = Sum.inr b) ∧
    (∀ x ∈ B.getLast?, ρ (Sum.inr x) = Sum.inl c) := by
  obtain ⟨h1, h2⟩ := h
  have pair := List.isChain_iff_forall_rel_of_append_cons_cons.mp h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨F0, rfl⟩ : ∃ F0, F = y :: F0 := by
      cases F with
      | nil => simp at hy
      | cons a l => simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; exact ⟨l, by rw [hy]⟩
    exact pair (l₁ := []) (l₂ := F0.map Sum.inr ++ [Sum.inl q] ++ B.map Sum.inr) (by simp)
  · have := h1.infix (l₁ := F.map Sum.inr) ⟨[Sum.inl c], [Sum.inl q] ++ B.map Sum.inr, by simp⟩
    exact (List.isChain_map (f := Sum.inr) (R := fun a b : D ⊕ Y => ρ a = b)).mp this
  · intro x hx
    obtain ⟨F1, rfl⟩ : ∃ F1, F = F1 ++ [x] := by
      rcases List.eq_nil_or_concat F with h0 | ⟨L, b, hLb⟩
      · simp [h0] at hx
      · rw [hLb] at hx; simp at hx; exact ⟨L, by rw [hLb, hx, List.concat_eq_append]⟩
    exact pair (l₁ := [Sum.inl c] ++ F1.map Sum.inr) (l₂ := B.map Sum.inr) (by simp)
  · intro y hy
    obtain ⟨B0, rfl⟩ : ∃ B0, B = y :: B0 := by
      cases B with
      | nil => simp at hy
      | cons a l => simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; exact ⟨l, by rw [hy]⟩
    exact pair (l₁ := [Sum.inl c] ++ F.map Sum.inr) (l₂ := B0.map Sum.inr) (by simp)
  · have := h1.suffix (l₁ := B.map Sum.inr) ⟨[Sum.inl c] ++ F.map Sum.inr ++ [Sum.inl q], by simp⟩
    exact (List.isChain_map (f := Sum.inr) (R := fun a b : D ⊕ Y => ρ a = b)).mp this
  · intro x hx
    obtain ⟨B1, rfl⟩ : ∃ B1, B = B1 ++ [x] := by
      rcases List.eq_nil_or_concat B with h0 | ⟨L, b, hLb⟩
      · simp [h0] at hx
      · rw [hLb] at hx; simp at hx; exact ⟨L, by rw [hLb, hx, List.concat_eq_append]⟩
    have hl : [Sum.inl c] ++ F.map Sum.inr ++ [Sum.inl q] ++ (B1 ++ [x]).map Sum.inr =
        ([Sum.inl c] ++ F.map Sum.inr ++ [Sum.inl q] ++ B1.map Sum.inr) ++ [Sum.inr x] := by simp
    exact h2 (Sum.inr x) (by rw [hl]; exact List.getLast?_concat ..) (Sum.inl c) (by simp)

theorem splice_face {φ : Equiv.Perm D} {ρ : Equiv.Perm (D ⊕ Y)} {P C S : List D} {F B : List Y}
    {c q : D} (hc : C.head? = some c) (hq : S.head? = some q) (hF : F ≠ []) (hB : B ≠ [])
    (hnd : (P ++ C ++ S).Nodup) (hφ : CycChain φ (P ++ C ++ S))
    (hρ : CycChain ρ ([Sum.inl c] ++ F.map Sum.inr ++ [Sum.inl q] ++ B.map Sum.inr))
    (hfix : ∀ z, z ∉ ([Sum.inl c] ++ F.map Sum.inr ++ [Sum.inl q] ++ B.map Sum.inr) → ρ z = z) :
    CycChain (ρ * Equiv.sumCongr φ (Equiv.refl Y))
      (P.map Sum.inl ++ F.map Sum.inr ++ S.map Sum.inl) ∧
    CycChain (ρ * Equiv.sumCongr φ (Equiv.refl Y)) (C.map Sum.inl ++ B.map Sum.inr) := by
  obtain ⟨hρa, hρb, hρc, hρd, hρe, hρf⟩ := rho_facts hρ
  obtain ⟨S₀, rfl⟩ : ∃ S₀, S = q :: S₀ := by
    cases S with
    | nil => simp at hq
    | cons a l => simp only [List.head?_cons, Option.some.injEq] at hq; exact ⟨l, by rw [hq]⟩
  obtain ⟨C₀, rfl⟩ : ∃ C₀, C = c :: C₀ := by
    cases C with
    | nil => simp at hc
    | cons a l => simp only [List.head?_cons, Option.some.injEq] at hc; exact ⟨l, by rw [hc]⟩
  have hcC : c ∈ c :: C₀ := List.mem_cons_self
  have hqS : q ∈ q :: S₀ := List.mem_cons_self
  have hnd1 := List.nodup_append.mp hnd
  have hnd2 := List.nodup_append.mp hnd1.1
  have hPC : ∀ x ∈ P, ∀ y ∈ c :: C₀, x ≠ y := fun x hx y hy => hnd2.2.2 x hx y hy
  have hPS : ∀ x ∈ P, ∀ y ∈ q :: S₀, x ≠ y := fun x hx y hy =>
    hnd1.2.2 x (List.mem_append_left _ hx) y hy
  have hCS : ∀ x ∈ c :: C₀, ∀ y ∈ q :: S₀, x ≠ y := fun x hx y hy =>
    hnd1.2.2 x (List.mem_append_right _ hx) y hy
  have hCnd : (c :: C₀).Nodup := hnd2.2.1
  have hSnd : (q :: S₀).Nodup := hnd1.2.1
  have hcC₀ : c ∉ C₀ := (List.nodup_cons.mp hCnd).1
  have hqS₀ : q ∉ S₀ := (List.nodup_cons.mp hSnd).1
  have safe : ∀ b, b ≠ c → b ≠ q → ρ (Sum.inl b) = Sum.inl b := by
    intro b h1 h2
    apply hfix
    simp [h1, h2]
  obtain ⟨hφ1, hφ2⟩ := hφ
  have hφP : P.IsChain (fun a b => φ a = b) := hφ1.infix ⟨[], (c :: C₀) ++ (q :: S₀), by simp⟩
  have hφC : (c :: C₀).IsChain (fun a b => φ a = b) := hφ1.infix ⟨P, q :: S₀, by simp⟩
  have hφS : (q :: S₀).IsChain (fun a b => φ a = b) := hφ1.infix ⟨P ++ (c :: C₀), [], by simp⟩
  have hjPC : ∀ x ∈ P.getLast?, ∀ y ∈ (c :: C₀).head?, φ x = y := by
    have := hφ1.infix (l₁ := P ++ (c :: C₀)) ⟨[], q :: S₀, by simp⟩
    exact (List.isChain_append.mp this).2.2
  have hjCS : ∀ x ∈ (c :: C₀).getLast?, ∀ y ∈ (q :: S₀).head?, φ x = y := by
    have := hφ1.infix (l₁ := (c :: C₀) ++ (q :: S₀)) ⟨P, [], by simp⟩
    have h2 := (List.isChain_append.mp this).2.2
    exact h2
  have hlast : (P ++ (c :: C₀) ++ (q :: S₀)).getLast? = (q :: S₀).getLast? :=
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
  have hwrap : ∀ z ∈ (q :: S₀).getLast?, (P = [] → φ z = c) ∧ (∀ p0 ∈ P.head?, φ z = p0) := by
    intro z hz
    refine ⟨fun hP => ?_, fun p0 hp0 => ?_⟩
    · subst hP
      exact hφ2 z (by rw [hlast]; exact hz) c (by simp)
    · have hP : P ≠ [] := by rintro rfl; simp at hp0
      apply hφ2 z (by rw [hlast]; exact hz)
      rw [List.head?_append_of_ne_nil _ (by simp), List.head?_append_of_ne_nil _ hP]
      exact hp0
  -- the chains of the new lists
  have hA : (P.map Sum.inl).IsChain (fun a b => (ρ * Equiv.sumCongr φ (Equiv.refl Y)) a = b) := by
    rw [List.isChain_map]
    refine hφP.imp_of_mem_imp ?_
    intro a b ha hb hab
    rw [pi_inl, hab]
    exact safe b (hPC b hb c hcC) (hPS b hb q hqS)
  have hFc : (F.map Sum.inr).IsChain (fun a b => (ρ * Equiv.sumCongr φ (Equiv.refl Y)) a = b) := by
    rw [List.isChain_map]
    exact hρb.imp (fun a b h => by rw [pi_inr]; exact h)
  have hBc : (B.map Sum.inr).IsChain (fun a b => (ρ * Equiv.sumCongr φ (Equiv.refl Y)) a = b) := by
    rw [List.isChain_map]
    exact hρe.imp (fun a b h => by rw [pi_inr]; exact h)
  have hSc : ((q :: S₀).map Sum.inl).IsChain
      (fun a b => (ρ * Equiv.sumCongr φ (Equiv.refl Y)) a = b) := by
    rw [List.isChain_map]
    refine hφS.imp_of_mem_tail_imp ?_
    intro a b ha hb hab
    rw [pi_inl, hab]
    refine safe b (fun h => ?_) (fun h => ?_)
    · exact hCS c hcC b (List.mem_cons_of_mem _ hb) h.symm
    · simp only [List.tail_cons] at hb; exact hqS₀ (h ▸ hb)
  have hCc : ((c :: C₀).map Sum.inl).IsChain
      (fun a b => (ρ * Equiv.sumCongr φ (Equiv.refl Y)) a = b) := by
    rw [List.isChain_map]
    refine hφC.imp_of_mem_tail_imp ?_
    intro a b ha hb hab
    rw [pi_inl, hab]
    refine safe b (fun h => ?_) (fun h => ?_)
    · simp only [List.tail_cons] at hb; exact hcC₀ (h ▸ hb)
    · exact hCS b (List.mem_cons_of_mem _ hb) q hqS h
  constructor
  · refine ⟨?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨?_, hSc, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hA, hFc, ?_⟩
        intro x hx y hy
        rw [List.getLast?_map] at hx
        rw [List.head?_map] at hy
        obtain ⟨p, hp, rfl⟩ := Option.mem_map.mp hx
        obtain ⟨f, hf, rfl⟩ := Option.mem_map.mp hy
        rw [pi_inl, hjPC p hp c (by simp)]
        exact hρa f hf
      · intro x hx y hy
        rw [List.getLast?_append_of_ne_nil _ (by simpa using hF), List.getLast?_map] at hx
        rw [List.head?_map] at hy
        obtain ⟨f, hf, rfl⟩ := Option.mem_map.mp hx
        obtain ⟨q', hq', rfl⟩ := Option.mem_map.mp hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq'
        subst hq'
        rw [pi_inr]
        exact hρc f hf
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_map] at hx
      obtain ⟨z, hz, rfl⟩ := Option.mem_map.mp hx
      obtain ⟨hw1, hw2⟩ := hwrap z hz
      by_cases hP : P = []
      · subst hP
        rw [List.map_nil, List.nil_append, List.head?_append_of_ne_nil _ (by simpa using hF),
          List.head?_map] at hy
        obtain ⟨f, hf, rfl⟩ := Option.mem_map.mp hy
        rw [pi_inl, hw1 rfl]
        exact hρa f hf
      · rw [List.head?_append_of_ne_nil _ (by simp [hP]),
          List.head?_append_of_ne_nil _ (by simpa using hP), List.head?_map] at hy
        obtain ⟨p0, hp0, rfl⟩ := Option.mem_map.mp hy
        rw [pi_inl, hw2 p0 hp0]
        exact safe p0 (hPC p0 (List.mem_of_mem_head? hp0) c hcC)
          (hPS p0 (List.mem_of_mem_head? hp0) q hqS)
  · refine ⟨?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hCc, hBc, ?_⟩
      intro x hx y hy
      rw [List.getLast?_map] at hx
      rw [List.head?_map] at hy
      obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hy
      rw [pi_inl, hjCS a ha q (by simp)]
      exact hρd b hb
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (by simpa using hB), List.getLast?_map] at hx
      rw [List.head?_append_of_ne_nil _ (by simp), List.head?_map] at hy
      obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hx
      obtain ⟨c', hc', rfl⟩ := Option.mem_map.mp hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
      subst hc'
      rw [pi_inr]
      exact hρf b hb

/-- The cycle `φ ⊕ id` composed with a permutation fixing the cycle's entries still moves along it. -/
theorem splice_other {φ : Equiv.Perm D} {ρ : Equiv.Perm (D ⊕ Y)} {l : List D}
    (hl : CycChain φ l) (hs : ∀ b ∈ l, ρ (Sum.inl b) = Sum.inl b) :
    CycChain (ρ * Equiv.sumCongr φ (Equiv.refl Y)) (l.map Sum.inl) := by
  obtain ⟨h1, h2⟩ := hl
  refine ⟨?_, ?_⟩
  · rw [List.isChain_map]
    refine h1.imp_of_mem_imp ?_
    intro a b ha hb hab
    rw [pi_inl, hab]
    exact hs b hb
  · intro x hx y hy
    rw [List.getLast?_map] at hx
    rw [List.head?_map] at hy
    obtain ⟨z, hz, rfl⟩ := Option.mem_map.mp hx
    obtain ⟨u, hu, rfl⟩ := Option.mem_map.mp hy
    rw [pi_inl, h2 z hz u hu]
    exact hs u (List.mem_of_mem_head? hu)

theorem rho_facts_pendant {ρ : Equiv.Perm (D ⊕ Y)} {q : D} {W : List Y}
    (h : CycChain ρ ([Sum.inl q] ++ W.map Sum.inr)) :
    (∀ y ∈ W.head?, ρ (Sum.inl q) = Sum.inr y) ∧ W.IsChain (fun a b => ρ (Sum.inr a) = Sum.inr b) ∧
    (∀ x ∈ W.getLast?, ρ (Sum.inr x) = Sum.inl q) := by
  obtain ⟨h1, h2⟩ := h
  have pair := List.isChain_iff_forall_rel_of_append_cons_cons.mp h1
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨W0, rfl⟩ : ∃ W0, W = y :: W0 := by
      cases W with
      | nil => simp at hy
      | cons a l =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact ⟨l, by rw [hy]⟩
    exact pair (l₁ := []) (l₂ := W0.map Sum.inr) (by simp)
  · have := h1.suffix (l₁ := W.map Sum.inr) ⟨[Sum.inl q], by simp⟩
    exact (List.isChain_map (f := Sum.inr) (R := fun a b : D ⊕ Y => ρ a = b)).mp this
  · intro x hx
    obtain ⟨W1, rfl⟩ : ∃ W1, W = W1 ++ [x] := by
      rcases List.eq_nil_or_concat W with h0 | ⟨L, b, hLb⟩
      · simp [h0] at hx
      · rw [hLb] at hx; simp at hx; exact ⟨L, by rw [hLb, hx, List.concat_eq_append]⟩
    have hl : [Sum.inl q] ++ (W1 ++ [x]).map Sum.inr =
        ([Sum.inl q] ++ W1.map Sum.inr) ++ [Sum.inr x] := by simp
    exact h2 (Sum.inr x) (by rw [hl]; exact List.getLast?_concat ..) (Sum.inl q) (by simp)

theorem splice_pendant {φ : Equiv.Perm D} {ρ : Equiv.Perm (D ⊕ Y)} {U S : List D} {W : List Y}
    {q : D} (hq : S.head? = some q) (hU : U ≠ []) (hW : W ≠ []) (hnd : (U ++ S).Nodup)
    (hφ : CycChain φ (U ++ S)) (hρ : CycChain ρ ([Sum.inl q] ++ W.map Sum.inr))
    (hfix : ∀ z, z ∉ ([Sum.inl q] ++ W.map Sum.inr) → ρ z = z) :
    CycChain (ρ * Equiv.sumCongr φ (Equiv.refl Y))
      (U.map Sum.inl ++ W.map Sum.inr ++ S.map Sum.inl) := by
  obtain ⟨hρa, hρb, hρc⟩ := rho_facts_pendant hρ
  obtain ⟨S₀, rfl⟩ : ∃ S₀, S = q :: S₀ := by
    cases S with
    | nil => simp at hq
    | cons a l => simp only [List.head?_cons, Option.some.injEq] at hq; exact ⟨l, by rw [hq]⟩
  have hnd1 := List.nodup_append.mp hnd
  have hUS : ∀ x ∈ U, ∀ y ∈ q :: S₀, x ≠ y := fun x hx y hy => hnd1.2.2 x hx y hy
  have hqS₀ : q ∉ S₀ := (List.nodup_cons.mp hnd1.2.1).1
  have safe : ∀ b, b ≠ q → ρ (Sum.inl b) = Sum.inl b := by
    intro b h1
    apply hfix
    simp [h1]
  obtain ⟨hφ1, hφ2⟩ := hφ
  have hφU : U.IsChain (fun a b => φ a = b) := hφ1.infix ⟨[], q :: S₀, by simp⟩
  have hφS : (q :: S₀).IsChain (fun a b => φ a = b) := hφ1.infix ⟨U, [], by simp⟩
  have hjUS : ∀ x ∈ U.getLast?, ∀ y ∈ (q :: S₀).head?, φ x = y :=
    (List.isChain_append.mp hφ1).2.2
  have hUc : (U.map Sum.inl).IsChain (fun a b => (ρ * Equiv.sumCongr φ (Equiv.refl Y)) a = b) := by
    rw [List.isChain_map]
    refine hφU.imp_of_mem_imp ?_
    intro a b ha hb hab
    rw [pi_inl, hab]
    exact safe b (hUS b hb q List.mem_cons_self)
  have hWc : (W.map Sum.inr).IsChain (fun a b => (ρ * Equiv.sumCongr φ (Equiv.refl Y)) a = b) := by
    rw [List.isChain_map]
    exact hρb.imp (fun a b h => by rw [pi_inr]; exact h)
  have hSc : ((q :: S₀).map Sum.inl).IsChain
      (fun a b => (ρ * Equiv.sumCongr φ (Equiv.refl Y)) a = b) := by
    rw [List.isChain_map]
    refine hφS.imp_of_mem_tail_imp ?_
    intro a b ha hb hab
    rw [pi_inl, hab]
    refine safe b (fun h => ?_)
    simp only [List.tail_cons] at hb; exact hqS₀ (h ▸ hb)
  refine ⟨?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨?_, hSc, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hUc, hWc, ?_⟩
      intro x hx y hy
      rw [List.getLast?_map] at hx
      rw [List.head?_map] at hy
      obtain ⟨u, hu, rfl⟩ := Option.mem_map.mp hx
      obtain ⟨w, hw, rfl⟩ := Option.mem_map.mp hy
      rw [pi_inl, hjUS u hu q (by simp)]
      exact hρa w hw
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (by simpa using hW), List.getLast?_map] at hx
      rw [List.head?_map] at hy
      obtain ⟨w, hw, rfl⟩ := Option.mem_map.mp hx
      obtain ⟨q', hq', rfl⟩ := Option.mem_map.mp hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq'
      subst hq'
      rw [pi_inr]
      exact hρc w hw
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_map] at hx
    rw [List.head?_append_of_ne_nil _ (by simp [hU]),
      List.head?_append_of_ne_nil _ (by simpa using hU), List.head?_map] at hy
    obtain ⟨z, hz, rfl⟩ := Option.mem_map.mp hx
    obtain ⟨u0, hu0, rfl⟩ := Option.mem_map.mp hy
    have hz' : (U ++ q :: S₀).getLast? = some z := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)]; exact hz
    have hu0' : (U ++ q :: S₀).head? = some u0 := by
      rw [List.head?_append_of_ne_nil _ hU]; exact hu0
    rw [pi_inl, hφ2 z hz' u0 hu0']
    exact safe u0 (hUS u0 (List.mem_of_mem_head? hu0) q List.mem_cons_self)

end QMap

end BipolarBusemann

end
