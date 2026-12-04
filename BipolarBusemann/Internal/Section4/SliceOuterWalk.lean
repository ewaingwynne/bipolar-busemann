module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceSFMFrame

/-!
# Slice structure (packet SS), round 3: the rotation at the vertices of a closed boundary walk

Abstract stage-level analysis.  `WalkCol s hs hc cW l`: `l` is a closed walk of darts of the stage with injective
ends, `hc` is a dart function with `hc (d xor 1) = hc d + cW d` and `hc (rot D) = hc D + cW (rot D)` (a face
colouring), and the weight `cW` is the indicator (mod two) of the darts of `l` and their reverses.

* `WalkCol.junction`: at the vertex between two consecutive darts `d`, `d'` of `l`, the rotation started at `d'`
  first meets a dart of `l ∪ l⁻¹` at the reverse of `d`; the darts strictly in between (the sector on the left
  of the walk) and their reverses have the colour of `d'`.
* `WalkCol.junction_inner`: the same started at the reverse of `d` and arriving at `d'` (the sector on the
  right of the walk): the darts in between and their reverses have the colour of the reverse of `d`.
* `WalkCol.const`: `hc` is constant on `l`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState

open Classical in
/-- A closed boundary walk `l` of the stage `s` with a face colouring `hc` whose flip weight `cW` is carried by
`l` (see the module docstring). -/
structure WalkCol (s : KState) (hs : Good s) (hc cW : ℕ → ZMod 2) (l : List ℕ) : Prop where
  rotRule : ∀ D : Fin (2 * s.E.length), hc ((kmapCM s hs).rot D).1 = hc D.1 + cW ((kmapCM s hs).rot D).1
  flipRule : ∀ d < 2 * s.E.length, hc (d ^^^ 1) = hc d + cW d
  cW_eq : ∀ E < 2 * s.E.length, cW E = (if E ∈ l then 1 else 0) + (if E ^^^ 1 ∈ l then 1 else 0)
  lt : ∀ d ∈ l, d < 2 * s.E.length
  nodup : l.Nodup
  walk : ∃ a, Walk s a l a
  enInj : ∀ d ∈ l, ∀ d' ∈ l, s.en d = s.en d' → d = d'

namespace WalkCol

variable {s : KState} {hs : Good s} {hc cW : ℕ → ZMod 2} {l : List ℕ}

theorem getElem_idx_congr {l : List ℕ} {a b : ℕ} (h : a = b) (ha : a < l.length) :
    l[a] = l[b]'(h ▸ ha) := by subst h; rfl

/-- The dart of `l` starting at the end of `l[i]` is the cyclic successor of `l[i]`. -/
theorem succ_unique (W : WalkCol s hs hc cW l) {i : ℕ} (hi : i < l.length) {E : ℕ} (hE : E ∈ l)
    (hv : s.vt E = s.en l[i]) : E = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨a, hw⟩ := W.walk
  obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hE
  -- the cyclic predecessor of `i'`
  obtain ⟨i'', hi'', hsucc⟩ : ∃ i'', i'' < l.length ∧ (i'' + 1) % l.length = i' := by
    rcases Nat.eq_zero_or_pos i' with h0 | hpos
    · exact ⟨l.length - 1, by omega, by rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self, h0]⟩
    · exact ⟨i' - 1, by omega, by rw [show i' - 1 + 1 = i' by omega, Nat.mod_eq_of_lt hi']⟩
  have h1 := hw.succ_closed hi''
  rw [getElem_idx_congr hsucc (Nat.mod_lt _ (by omega))] at h1
  have h2 : l[i''] = l[i] :=
    W.enInj _ (List.getElem_mem hi'') _ (List.getElem_mem hi) (h1.symm.trans hv)
  have h3 : i'' = i := (W.nodup.getElem_inj_iff).mp h2
  subst h3
  exact (getElem_idx_congr hsucc (Nat.mod_lt _ (by omega))).symm

/-- The darts of `l ∪ l⁻¹` at the vertex between `l[i]` and its successor. -/
theorem cdarts_at (W : WalkCol s hs hc cW l) {i : ℕ} (hi : i < l.length) {E : ℕ}
    (hE : E ∈ l ∨ E ^^^ 1 ∈ l) (hv : s.vt E = s.en l[i]) :
    E = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) ∨ E = l[i] ^^^ 1 := by
  rcases hE with h | h
  · exact Or.inl (W.succ_unique hi h hv)
  · right
    have h1 : s.en (E ^^^ 1) = s.en l[i] := by
      have := vt_xor1 s (E ^^^ 1); rw [xor1_xor1] at this; rw [← this, hv]
    have := W.enInj _ h _ (List.getElem_mem hi) h1
    rw [← this, xor1_xor1]

/-- First return of the rotation to `l ∪ l⁻¹` from one of the two darts `A`, `T` of `l ∪ l⁻¹` at a vertex:
it is the other one. -/
theorem first_return (W : WalkCol s hs hc cW l) {A T : Fin (2 * s.E.length)} (hv : s.vt A.1 = s.vt T.1)
    (honly : ∀ E : Fin (2 * s.E.length), s.vt E.1 = s.vt A.1 → (E.1 ∈ l ∨ E.1 ^^^ 1 ∈ l) →
      E = A ∨ E = T) :
    ∃ m, 0 < m ∧ ((kmapCM s hs).rot ^ m) A = T ∧
      ∀ j, 0 < j → j < m → (((kmapCM s hs).rot ^ j) A).1 ∉ l ∧ (((kmapCM s hs).rot ^ j) A).1 ^^^ 1 ∉ l := by
  classical
  by_cases hAT : A = T
  · subst hAT
    have hex : ∃ m, 0 < m ∧ ((kmapCM s hs).rot ^ m) A = A :=
      ⟨orderOf (kmapCM s hs).rot, orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩
    obtain ⟨hpos, hm⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, hpos, hm, fun j hj hjm => ?_⟩
    by_contra hcon
    have hmem : (((kmapCM s hs).rot ^ j) A).1 ∈ l ∨ (((kmapCM s hs).rot ^ j) A).1 ^^^ 1 ∈ l := by
      by_contra hh; exact hcon ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
    have := honly _ (vt_rot_pow hs A j) hmem
    exact Nat.find_min hex hjm ⟨hj, by rcases this with h | h <;> exact h⟩
  · have hsc : (kmapCM s hs).rot.SameCycle A T := (Good.vt_eq_iff hs).mp hv
    obtain ⟨m0, hm0⟩ := hsc.exists_nat_pow_eq
    have hex : ∃ m, ((kmapCM s hs).rot ^ m) A = T := ⟨m0, hm0⟩
    have hm := Nat.find_spec hex
    have hpos : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h
      · rw [h0] at hm; exact absurd (by simpa using hm) hAT
      · exact h
    refine ⟨Nat.find hex, hpos, hm, fun j hj hjm => ?_⟩
    by_contra hcon
    have hmem : (((kmapCM s hs).rot ^ j) A).1 ∈ l ∨ (((kmapCM s hs).rot ^ j) A).1 ^^^ 1 ∈ l := by
      by_contra hh; exact hcon ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
    rcases honly _ (vt_rot_pow hs A j) hmem with h | h
    · apply Nat.find_min hex (show Nat.find hex - j < Nat.find hex by omega)
      have : ((kmapCM s hs).rot ^ (Nat.find hex)) A =
          ((kmapCM s hs).rot ^ (Nat.find hex - j)) (((kmapCM s hs).rot ^ j) A) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [h] at this
      rw [← this, hm]
    · exact Nat.find_min hex hjm h

/-- Constancy of the colour on a sector free of darts of `l ∪ l⁻¹`. -/
theorem sector_const (W : WalkCol s hs hc cW l) (A : Fin (2 * s.E.length)) (m : ℕ)
    (hfree : ∀ j, 0 < j → j < m → (((kmapCM s hs).rot ^ j) A).1 ∉ l ∧
      (((kmapCM s hs).rot ^ j) A).1 ^^^ 1 ∉ l) :
    ∀ j < m, hc (((kmapCM s hs).rot ^ j) A).1 = hc A.1 ∧
      hc ((((kmapCM s hs).rot ^ j) A).1 ^^^ 1) = hc A.1 + cW (((kmapCM s hs).rot ^ j) A).1 := by
  intro j hj
  have h1 : hc (((kmapCM s hs).rot ^ j) A).1 = hc A.1 := by
    refine orbit_const_zmod2 (kmapCM s hs).rot (fun D => hc D.1) (fun D => cW ((kmapCM s hs).rot D).1)
      (fun D => W.rotRule D) A j (fun i hi => ?_)
    have e : (kmapCM s hs).rot (((kmapCM s hs).rot ^ i) A) = ((kmapCM s hs).rot ^ (i + 1)) A := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    show cW ((kmapCM s hs).rot (((kmapCM s hs).rot ^ i) A)).1 = 0
    rw [e, W.cW_eq _ (((kmapCM s hs).rot ^ (i + 1)) A).2]
    obtain ⟨h2, h3⟩ := hfree (i + 1) (by omega) (by omega)
    rw [ite_eq_right h2, ite_eq_right h3, add_zero]
  exact ⟨h1, by rw [W.flipRule _ (((kmapCM s hs).rot ^ j) A).2, h1]⟩

theorem cW_xor (W : WalkCol s hs hc cW l) {d : ℕ} (hd : d < 2 * s.E.length) : cW (d ^^^ 1) = cW d := by
  rw [W.cW_eq _ (xor1_lt hd), W.cW_eq _ hd, xor1_xor1, add_comm]

/-- **The junction, outer side.** -/
theorem junction (W : WalkCol s hs hc cW l) {i : ℕ} (hi : i < l.length) :
    ∃ m, 0 < m ∧
      (((kmapCM s hs).rot ^ m) ⟨l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)),
        W.lt _ (List.getElem_mem _)⟩).1 = l[i] ^^^ 1 ∧
      (∀ j, 0 < j → j < m → ∀ E, E = (((kmapCM s hs).rot ^ j) ⟨l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)),
        W.lt _ (List.getElem_mem _)⟩).1 → E ∉ l ∧ E ^^^ 1 ∉ l ∧
          hc E = hc (l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∧
          hc (E ^^^ 1) = hc (l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)))) ∧
      hc (l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) = hc l[i] := by
  obtain ⟨a, hw⟩ := W.walk
  have hlt := W.lt _ (List.getElem_mem hi)
  set A : Fin (2 * s.E.length) := ⟨l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)),
    W.lt _ (List.getElem_mem _)⟩ with hA
  set T : Fin (2 * s.E.length) := ⟨l[i] ^^^ 1, xor1_lt hlt⟩ with hT
  have hvA : s.vt A.1 = s.en l[i] := hw.succ_closed hi
  have hvT : s.vt T.1 = s.en l[i] := vt_xor1 s _
  obtain ⟨m, hpos, hm, hfree⟩ := W.first_return (A := A) (T := T) (hvA.trans hvT.symm) (by
    intro E hE hmem
    rcases W.cdarts_at hi hmem (hE.trans hvA) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h))
  have hsec := W.sector_const A m hfree
  refine ⟨m, hpos, congrArg Fin.val hm, fun j hj hjm E hE => ?_, ?_⟩
  · subst hE
    obtain ⟨h1, h2⟩ := hfree j hj hjm
    obtain ⟨h3, h4⟩ := hsec j hjm
    refine ⟨h1, h2, h3, ?_⟩
    rw [h4, W.cW_eq _ (((kmapCM s hs).rot ^ j) A).2, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
  · -- the colour of `T` computed in two ways
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 := (hsec m' (by omega)).1
    have h2 := W.rotRule (((kmapCM s hs).rot ^ m') A)
    have e : (kmapCM s hs).rot (((kmapCM s hs).rot ^ m') A) = T := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hm
    rw [e, h1] at h2
    have h3 := W.flipRule _ hlt
    have h4 := W.cW_xor hlt
    change hc (l[i] ^^^ 1) = hc A.1 + cW (l[i] ^^^ 1) at h2
    change hc A.1 = hc l[i]
    linear_combination h3 - h2 - h4

/-- **The junction, inner side.** -/
theorem junction_inner (W : WalkCol s hs hc cW l) {i : ℕ} (hi : i < l.length) :
    ∃ m, 0 < m ∧
      (((kmapCM s hs).rot ^ m) ⟨l[i] ^^^ 1, xor1_lt (W.lt _ (List.getElem_mem hi))⟩).1 =
        l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) ∧
      ∀ j, 0 < j → j < m → ∀ E,
        E = (((kmapCM s hs).rot ^ j) ⟨l[i] ^^^ 1, xor1_lt (W.lt _ (List.getElem_mem hi))⟩).1 →
        E ∉ l ∧ E ^^^ 1 ∉ l ∧ hc E = hc (l[i] ^^^ 1) ∧ hc (E ^^^ 1) = hc (l[i] ^^^ 1) := by
  obtain ⟨a, hw⟩ := W.walk
  have hlt := W.lt _ (List.getElem_mem hi)
  set A : Fin (2 * s.E.length) := ⟨l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)),
    W.lt _ (List.getElem_mem _)⟩ with hA
  set T : Fin (2 * s.E.length) := ⟨l[i] ^^^ 1, xor1_lt hlt⟩ with hT
  have hvA : s.vt A.1 = s.en l[i] := hw.succ_closed hi
  have hvT : s.vt T.1 = s.en l[i] := vt_xor1 s _
  obtain ⟨m, hpos, hm, hfree⟩ := W.first_return (A := T) (T := A) (hvT.trans hvA.symm) (by
    intro E hE hmem
    rcases W.cdarts_at hi hmem (hE.trans hvT) with h | h
    · exact Or.inr (Fin.ext h)
    · exact Or.inl (Fin.ext h))
  have hsec := W.sector_const T m hfree
  refine ⟨m, hpos, congrArg Fin.val hm, fun j hj hjm E hE => ?_⟩
  subst hE
  obtain ⟨h1, h2⟩ := hfree j hj hjm
  obtain ⟨h3, h4⟩ := hsec j hjm
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4, W.cW_eq _ (((kmapCM s hs).rot ^ j) T).2, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]

/-- The colour is constant on the walk. -/
theorem const (W : WalkCol s hs hc cW l) {i₀ : ℕ} (hi₀ : i₀ < l.length) :
    ∀ d ∈ l, hc d = hc l[i₀] := by
  have step : ∀ n, hc (l[(i₀ + n) % l.length]'(Nat.mod_lt _ (by omega))) = hc l[i₀] := by
    intro n
    induction n with
    | zero => rw [getElem_idx_congr (show (i₀ + 0) % l.length = i₀ by simp [Nat.mod_eq_of_lt hi₀]) (Nat.mod_lt _ (by omega))]
    | succ n ih =>
      obtain ⟨-, -, -, -, h⟩ := W.junction (i := (i₀ + n) % l.length) (Nat.mod_lt _ (by omega))
      rw [getElem_idx_congr (show ((i₀ + n) % l.length + 1) % l.length = (i₀ + (n + 1)) % l.length by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]) (Nat.mod_lt _ (by omega))] at h
      rw [h, ih]
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have := step (i + (l.length - i₀))
  rw [getElem_idx_congr (show (i₀ + (i + (l.length - i₀))) % l.length = i by
    rw [show i₀ + (i + (l.length - i₀)) = i + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]) (Nat.mod_lt _ (by omega))] at this
  exact this

end WalkCol

end BipolarBusemann.Internal.Section4

end
