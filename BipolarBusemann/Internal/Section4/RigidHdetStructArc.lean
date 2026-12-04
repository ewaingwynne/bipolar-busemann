module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructCover

/-!
# The inserted block is an arc of the rotation cycle of `s` (packet G-ST, part (c))

`NFR s S π`: the first return of the rotation of `S` to the image darts `pD π w` of darts of `s` is the image of the
rotation of `s` (the conclusion of `EmbV.rot_firstRet`).

* `nConsec`: if two image darts `pD π w₀`, `pD π w₁` are joined by the rotation of `S` through darts that are not image
  darts (so only old-only darts), then `w₁ = s.leftNb w₀`.
* `block_mem_N`: every dart of a block is an image dart (`Cover`).
* `block_chain`: consecutive darts of a block are consecutive in the rotation of `s`.
* `block_entry`, `block_exit`: the block is entered from the previous image dart, and left to the next one, by
  `s.leftNb`: the block is the `s`-arc between the two interface darts.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- the first-return clause of the embedding -/
def NFR (s S : KState) (π : ℕ → ℕ) : Prop :=
  ∀ d, d < 2 * s.E.length → ∃ m, 0 < m ∧ S.rotIter? m (pD π d) = (s.leftNb d).map (pD π) ∧
    ∀ j, 0 < j → j < m → ∀ z, S.rotIter? j (pD π d) = some z → ∀ w, w < 2 * s.E.length → z ≠ pD π w

/-- two image darts that are rotation-consecutive in `S` up to non-image darts are consecutive in `s` -/
theorem nConsec {s S : KState} {π : ℕ → ℕ} (hs : Good s) (hN : NFR s S π)
    (hinj : ∀ e e', e < s.E.length → e' < s.E.length → π e = π e' → e = e') {w0 w1 k : ℕ}
    (h0 : w0 < 2 * s.E.length) (h1 : w1 < 2 * s.E.length) (hk : 0 < k)
    (hr : S.rotIter? k (pD π w0) = some (pD π w1))
    (hmid : ∀ j, 0 < j → j < k → ∀ z, S.rotIter? j (pD π w0) = some z →
      ∀ w, w < 2 * s.E.length → z ≠ pD π w) : s.leftNb w0 = some w1 := by
  obtain ⟨m, hm, hmr, hmin⟩ := hN w0 h0
  have hex : ∀ i, i ≤ k → ∃ y, S.rotIter? i (pD π w0) = some y := fun i hi =>
    rotIter_some_of_le hi hr
  obtain ⟨w', hw'⟩ : ∃ w', s.leftNb w0 = some w' := by
    obtain ⟨y, hy⟩ := hex (min m k) (min_le_right _ _)
    rcases Nat.le_total m k with hmk | hkm
    · rw [min_eq_left hmk] at hy
      rw [hy] at hmr
      cases h : s.leftNb w0 with
      | none => rw [h] at hmr; simp at hmr
      | some w' => exact ⟨w', rfl⟩
    · exact ⟨(s.leftNb w0).getD 0, by
        cases h : s.leftNb w0 with
        | some w' => rfl
        | none =>
          exfalso
          rw [h] at hmr
          have := hmin k hk
          rcases lt_or_ge k m with hkm' | hkm'
          · exact this hkm' _ hr w1 h1 rfl
          · have := hex m hkm'
            obtain ⟨y', hy'⟩ := hex m (by omega)
            rw [hy'] at hmr; simp at hmr⟩
  have hw'lt : w' < 2 * s.E.length := leftNb_lt hs h0 hw'
  rw [hw'] at hmr
  simp only [Option.map_some] at hmr
  rcases lt_trichotomy m k with hmk | hmk | hmk
  · exact absurd rfl (hmid m hm hmk _ hmr w' hw'lt)
  · subst hmk
    rw [hr] at hmr
    have := pD_inj_of_einj hinj h1 hw'lt (Option.some.inj hmr)
    rw [hw', this]
  · exact absurd rfl (hmin k hk hmk _ hr w1 h1)

theorem pD_cases {s : KState} {π : ℕ → ℕ} {b : ℕ} (w : ℕ) (hw : π w = b / 2) :
    pD π (2 * w + b % 2) = b := by
  have h1 : (2 * w + b % 2) / 2 = w := by omega
  have h2 : (2 * w + b % 2) % 2 = b % 2 := by omega
  unfold pD
  rw [h1, h2, hw]
  omega

/-- every dart of a block is an image dart -/
theorem block_mem_N {T s S : KState} {π : ℕ → ℕ} (hS : Good S) (hC : Cover T s S π) {d : ℕ}
    (hd : d < 2 * T.E.length) (hle : T.E.length ≤ S.E.length) {B : List ℕ} (hB : IsBlock T S d B)
    {i : ℕ} (hi : i < B.length) : ∃ w, w < 2 * s.E.length ∧ pD π w = B[i] := by
  obtain ⟨h1, h2⟩ := hB.1 i hi
  have hdS : d < 2 * S.E.length := by omega
  obtain ⟨hlt, -⟩ := Internal.Quadrant.rotIter_vt hS (i + 1) d hdS _ h1
  rcases hC (B[i] / 2) (by omega) with h3 | ⟨w, hw, hwe⟩
  · omega
  · exact ⟨2 * w + B[i] % 2, by omega, pD_cases (s := s) w hwe⟩

/-- consecutive darts of a block are consecutive in the rotation of `s` -/
theorem block_chain {T s S : KState} {π : ℕ → ℕ} (hs : Good s) (hN : NFR s S π)
    (hinj : ∀ e e', e < s.E.length → e' < s.E.length → π e = π e' → e = e') {d : ℕ} {B : List ℕ}
    (hB : IsBlock T S d B) {i : ℕ} (hi : i + 1 < B.length) {w0 w1 : ℕ} (h0 : w0 < 2 * s.E.length)
    (h1 : w1 < 2 * s.E.length) (e0 : pD π w0 = B[i]) (e1 : pD π w1 = B[i + 1]) :
    s.leftNb w0 = some w1 := by
  have a0 := (hB.1 i (by omega)).1
  have a1 := (hB.1 (i + 1) hi).1
  refine nConsec hs hN hinj h0 h1 (k := 1) Nat.one_pos ?_ (fun j hj hj1 => by omega)
  have := rotIter_add S (i + 1) 1 d
  rw [a0, show i + 1 + 1 = i + 1 + 1 from rfl, a1] at this
  rw [e0, e1] at *
  simpa [rotIter_one] using this.symm

/-- the entry of the block: if the rotation of `S` leads from the image dart `pD π w₀` to the corner `d` through
non-image darts, then the first dart of the block is `pD π (s.leftNb w₀)` -/
theorem block_entry {T s S : KState} {π : ℕ → ℕ} (hs : Good s) (hN : NFR s S π)
    (hinj : ∀ e e', e < s.E.length → e' < s.E.length → π e = π e' → e = e') {d : ℕ} {B : List ℕ}
    (hB : IsBlock T S d B) (hne : B ≠ []) {w0 w1 k : ℕ} (h0 : w0 < 2 * s.E.length)
    (h1 : w1 < 2 * s.E.length) (e1 : pD π w1 = B[0]'(List.length_pos_of_ne_nil hne))
    (hk : S.rotIter? k (pD π w0) = some d)
    (hmid : ∀ j, 0 < j → j ≤ k → ∀ z, S.rotIter? j (pD π w0) = some z →
      ∀ w, w < 2 * s.E.length → z ≠ pD π w) : s.leftNb w0 = some w1 := by
  have a0 := (hB.1 0 (List.length_pos_of_ne_nil hne)).1
  refine nConsec hs hN hinj h0 h1 (k := k + 1) (Nat.succ_pos _) ?_ (fun j hj hjk => hmid j hj (by omega))
  rw [rotIter_add, hk]
  simp only [Option.bind_some, rotIter_one]
  have : S.rotIter? 1 d = S.leftNb d := rotIter_one S d
  rw [← rotIter_one, a0, e1]

/-- the exit of the block: the rotation of `S` leads from the last dart of the block to the next image dart through
non-image darts exactly when `s.leftNb` links the two -/
theorem block_exit {T s S : KState} {π : ℕ → ℕ} (hs : Good s) (hN : NFR s S π)
    (hinj : ∀ e e', e < s.E.length → e' < s.E.length → π e = π e' → e = e') {w0 w1 k : ℕ}
    (h0 : w0 < 2 * s.E.length) (h1 : w1 < 2 * s.E.length) (hk0 : 0 < k)
    (hk : S.rotIter? k (pD π w0) = some (pD π w1))
    (hmid : ∀ j, 0 < j → j < k → ∀ z, S.rotIter? j (pD π w0) = some z →
      ∀ w, w < 2 * s.E.length → z ≠ pD π w) : s.leftNb w0 = some w1 :=
  nConsec hs hN hinj h0 h1 hk0 hk hmid

end KState

end BipolarBusemann

end
