module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17Quad

/-!
# `prop_1_8_iv`: distances from the left boundary of the single-face bead (packet B12b)

For the stage of the single-face bead `(a, b)` of the quadrant map (`T17St a b m ζ`), with cut vertex `z = b`:

* `T17St.dist_left`: every directed path from the first interior left-boundary vertex `L_1 = lch a b 1` to `z` has length
  `a - 1`, so `XDP(L_1, z) = a - 1` (the interior left-boundary vertices have a single out-edge, and no path leaves
  `z` and returns);
* `T17St.path_zero`: the root edge followed by the right boundary is a path `0 → z` of length `b`, so
  `LDP(0, z) ≥ b` and `SDP(0, z) ≤ b`.

Every distance statement names the carrier `V := HalfPlane ζ` (ERRATA R6).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- Out-edges of the interior left-boundary vertices of the single-face bead. -/
theorem t17Ends_outL {a b e v : ℕ} {p : ℕ × ℕ} (ha : 1 ≤ a) (hv1 : b + 1 ≤ v) (hv2 : v + 1 ≤ b + a)
    (h : (t17Ends a b)[e]? = some p) (hp : p.1 = v) : p.2 = if v + 1 = b + a then b else v + 1 := by
  have hlen : e < (t17Ends a b).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  by_cases heb : e < b
  · exfalso
    rw [t17Ends_path heb] at h
    have := Option.some.inj h
    subst this
    simp only at hp
    omega
  · have hl : (t17Ends a b).length = a + b := by
      simp [t17Ends]
      omega
    obtain ⟨k, rfl⟩ : ∃ k, e = b + k := ⟨e - b, by omega⟩
    have hk : k < a := by omega
    rw [t17Ends_left hk] at h
    have := Option.some.inj h
    subst this
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp only [t17lch, if_true] at hp
      omega
    have hkv : t17lch a b k = b + k := by simp [t17lch, hk0, hk.ne]
    have hkv1 : t17lch a b (k + 1) = if k + 1 = a then b else b + (k + 1) := by
      simp [t17lch]
    simp only at hp ⊢
    rw [hkv] at hp
    rw [hkv1]
    split_ifs <;> omega

section Struct

variable {a b m : ℕ} {ζ : ℕ → Step}

/-- The invariant for paths from `L_1`. -/
def T17LeftInv (a b n len : ℕ) : Prop :=
  (b + 1 ≤ n ∧ n + 1 ≤ b + a ∧ len + 1 = n - b) ∨ (n = b ∧ len + 1 = a)

theorem T17St.pathPL (h : T17St a b m ζ) (c0 : HalfPlane ζ) (hc0 : hpNat c0 = t17lch a b 1) :
    ∀ (c : HalfPlane ζ) (p : Quiver.Path c0 c),
    T17LeftInv a b (hpNat c) p.length ∨ (b < hpNat c ∧ hpOf ζ b ∈ p.vertices) := by
  have hb := h.hb
  have ha := h.ha
  intro c p
  induction p with
  | nil =>
    left
    rw [hc0]
    unfold T17LeftInv t17lch
    simp only [Quiver.Path.length_nil]
    by_cases h1 : a = 1
    · subst h1
      right
      simp
    · left
      have : ¬ (1 = a) := fun h => h1 h.symm
      simp [this]
      omega
  | @cons c' c p' e ih =>
    obtain ⟨hact, hu, hw⟩ := e.2
    have hc0' : hpNat c ≠ 0 := by
      intro h0
      exact source_no_in ζ hact ((hw : edgeEnd ζ e.1 true = some (hpNat c)).trans (congrArg some h0))
    have hmem : ∀ x : HalfPlane ζ, x ∈ p'.vertices → x ∈ (p'.cons e).vertices := by
      intro x hx
      rw [Quiver.Path.mem_vertices_cons]
      exact Or.inl hx
    rcases ih with hI | ⟨h1, hz⟩
    · rcases hI with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩
      · -- interior left vertex: single out-edge
        left
        obtain ⟨hem, htl, hhd⟩ := t17_old_edge (u := hpNat c') h.hL h.hUR h.hz h.hB hact hu
          (by rw [h.hnv]; omega) (by rw [h.zid]; omega)
        have hget := h.ends_get hem
        have hout := t17Ends_outL h.ha h1 h2 hget (by simpa using htl)
        have hcc : hpNat c = if hpNat c' + 1 = b + a then b else hpNat c' + 1 := by
          have h4 : some (hpNat c) = some ((stageN ζ m).edge e.1).head :=
            (hw : edgeEnd ζ e.1 true = some (hpNat c)).symm.trans hhd
          have h5 := Option.some.inj h4
          simp only at hout
          omega
        simp only [Quiver.Path.length_cons, T17LeftInv]
        by_cases hlast : hpNat c' + 1 = b + a
        · simp only [hlast, if_true] at hcc
          right
          omega
        · simp only [hlast, if_false] at hcc
          left
          omega
      · -- at the cut vertex `z`
        right
        by_cases hc : b < hpNat c
        · refine ⟨hc, hmem _ ?_⟩
          have : hpOf ζ b = c' := h1.symm
          rw [this]
          exact Quiver.Path.end_mem_vertices p'
        · exfalso
          have hcv : hpNat c < a + b := by omega
          obtain ⟨r⟩ := h.hreach hcv
          exact t17_no_cycle (x := c') (y := hpOf ζ b) h1 Quiver.Path.nil e r
    · right
      by_cases hc : b < hpNat c
      · exact ⟨hc, hmem _ hz⟩
      · exfalso
        have hcv : hpNat c < a + b := by omega
        obtain ⟨r⟩ := h.hreach hcv
        obtain ⟨p1, p2, -⟩ := p'.exists_eq_comp_of_mem_vertices hz
        exact t17_no_cycle (x := hpOf ζ b) (y := hpOf ζ b) rfl p2 e r

theorem T17St.path_len_left (h : T17St a b m ζ) (c0 : HalfPlane ζ) (hc0 : hpNat c0 = t17lch a b 1)
    (p : Quiver.Path c0 (hpOf ζ b)) : p.length + 1 = a := by
  rcases h.pathPL c0 hc0 _ p with hI | ⟨h1, -⟩
  · rcases hI with ⟨h1, h2, h3⟩ | ⟨-, h3⟩
    · exfalso
      change b + 1 ≤ b at h1
      omega
    · exact h3
  · exact absurd h1 (lt_irrefl _)

theorem T17St.path_left1 (h : T17St a b m ζ) : ∀ k, 1 ≤ k → k ≤ a →
    ∃ r : Quiver.Path (hpOf ζ (t17lch a b 1)) (hpOf ζ (t17lch a b k)), r.length = k - 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; exact ⟨Quiver.Path.nil, rfl⟩
  | succ k hk ih =>
    intro hk'
    obtain ⟨r, hr⟩ := ih (by omega)
    obtain ⟨e⟩ := h.hom (e := b + k) (p := (t17lch a b k, t17lch a b (k + 1))) (t17Ends_left (by omega))
    exact ⟨r.cons e, by simp [hr]; omega⟩

theorem T17St.dist_left (h : T17St a b m ζ) (X : XDPKind) :
    XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ (t17lch a b 1)) (hpOf ζ b) =
      (((a - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have key := h.path_left1 a h.ha le_rfl
  have e : t17lch a b a = b := by
    have := h.ha
    simp [t17lch]
    omega
  rw [e] at key
  obtain ⟨r, hr⟩ := key
  refine t17_dist_of_all_len X r hr fun p => ?_
  have := h.path_len_left (hpOf ζ (t17lch a b 1)) rfl p
  omega

theorem T17St.path_zero (h : T17St a b m ζ) :
    ∃ r : Quiver.Path (hpOf ζ 0) (hpOf ζ b), r.length = b := by
  have key := h.path_right (b - 1) (by have := h.hb; omega)
  have e : 1 + (b - 1) = b := by have := h.hb; omega
  rw [e] at key
  obtain ⟨r, hr⟩ := key
  obtain ⟨e0⟩ := h.hom (e := 0) (p := (0, 1)) (t17Ends_path (a := a) (by have := h.hb; omega))
  refine ⟨e0.toPath.comp r, ?_⟩
  simp only [Quiver.Path.length_comp, Quiver.Hom.toPath, Quiver.Path.length_cons, Quiver.Path.length_nil]
  have := h.hb
  omega

theorem T17St.ldp_zero_ge (h : T17St a b m ζ) :
    (((b : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist (V := HalfPlane ζ) XDPKind.ldp (hpOf ζ 0) (hpOf ζ b) := by
  obtain ⟨r, hr⟩ := h.path_zero
  have := DirectedDistances.length_le_ldp r
  rw [hr] at this
  exact this

theorem T17St.sdp_zero_le (h : T17St a b m ζ) :
    XDPKind.dist (V := HalfPlane ζ) XDPKind.sdp (hpOf ζ 0) (hpOf ζ b) ≤ (((b : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨r, hr⟩ := h.path_zero
  have := DirectedDistances.sdp_le_length r
  rw [hr] at this
  show ((DirectedDistances.sdp (hpOf ζ 0) (hpOf ζ b) : ℕ∞) : WithBot ℕ∞) ≤ _
  exact_mod_cast this

end Struct

end BipolarBusemann.Internal.Section4

end
