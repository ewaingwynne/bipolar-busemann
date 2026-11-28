module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneRotMain
public import BipolarBusemann.Internal.Quadrant.BeadRestrictFR
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab

/-!
# First returns to a dart set along a stage embedding (packet BH3)

`EmbV.firstRet_set`: let `Ts` be a set of darts of `s` and `TS` a set of darts of `S` whose members are all
images of darts of `s`, with `TS (pD π d) ↔ Ts d`.  A first return of the rotation of `s` to `Ts` is carried by
`pD π` to a first return of the rotation of `S` to `TS`.  This is the form needed for the restrictions
(`KSub`) of the two stages to edge sets that correspond under `π`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem EmbV.firstRet_set {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (hq : QExtra s)
    (h : EmbV s S π ψ) {Ts TS : ℕ → Prop} {V : ℕ → Prop}
    (hT1 : ∀ d, d < 2 * s.E.length → V (s.vt d) → (TS (pD π d) ↔ Ts d))
    (hT2 : ∀ d', d' < 2 * S.E.length → (∃ w, V w ∧ S.vt d' = ψ w) → TS d' →
      ∃ d, d < 2 * s.E.length ∧ d' = pD π d)
    {d m y : ℕ} (hd : d < 2 * s.E.length) (hVd : V (s.vt d)) (hm : 0 < m)
    (hy : s.rotIter? m d = some y)
    (hmin : ∀ j, 0 < j → j < m → ∀ z, s.rotIter? j d = some z → ¬ Ts z) :
    ∃ m', 0 < m' ∧ S.rotIter? m' (pD π d) = some (pD π y) ∧
      ∀ j, 0 < j → j < m' → ∀ z, S.rotIter? j (pD π d) = some z → ¬ TS z := by
  have key : ∀ i, i ≤ m → ∃ τ, S.rotIter? τ (pD π d) = (s.rotIter? i d).map (pD π) ∧
      (0 < i → 0 < τ) ∧ (i = 0 → τ = 0) ∧
      ∀ j, 0 < j → j < τ → ∀ z, S.rotIter? j (pD π d) = some z →
        (∀ w, w < 2 * s.E.length → z ≠ pD π w) ∨
        ∃ i' w, 0 < i' ∧ i' < i ∧ s.rotIter? i' d = some w ∧ z = pD π w := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨0, by simp [KState.rotIter?], fun h => absurd h (by omega), fun _ => rfl,
        fun j hj hj' => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨τ, hτ, hpos, h0, hmid⟩ := ih (by omega)
      obtain ⟨w, hw⟩ := rotIter_some_of_le (a := i) (by omega) hy
      obtain ⟨w', hw'⟩ := rotIter_some_of_le (a := i + 1) hi hy
      have hnext : s.leftNb w = some w' := by
        have : s.rotIter? (i + 1) d = (s.rotIter? i d).bind s.leftNb := rfl
        rw [hw] at this
        simpa [hw'] using this.symm
      have hwl : w < 2 * s.E.length := (Internal.Quadrant.rotIter_vt hs i d hd w hw).1
      obtain ⟨mi, hmi0, hmi, hmimin⟩ := h.rot_firstRet hs hS hq hwl
      rw [hnext] at hmi
      simp only [Option.map_some] at hmi
      refine ⟨τ + mi, ?_, fun _ => by omega, fun h' => by omega, ?_⟩
      · rw [rotIter_add, hτ, hw]
        simpa [hw'] using hmi
      · intro j hj hjlt z hz
        by_cases hjτ : j < τ
        · rcases hmid j hj hjτ z hz with h1 | ⟨i', w1, h1, h2, h3, h4⟩
          · exact Or.inl h1
          · exact Or.inr ⟨i', w1, h1, by omega, h3, h4⟩
        · by_cases hjeq : j = τ
          · subst hjeq
            rw [hτ, hw] at hz
            simp only [Option.map_some, Option.some.injEq] at hz
            have hipos : 0 < i := by
              by_contra hi0
              have := h0 (by omega)
              omega
            exact Or.inr ⟨i, w, hipos, by omega, hw, hz.symm⟩
          · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show τ ≤ j by omega)
            rw [rotIter_add, hτ, hw] at hz
            simp only [Option.map_some, Option.bind_some] at hz
            exact Or.inl (hmimin j' (by omega) (by omega) z hz)
  obtain ⟨τ, hτ, hpos, -, hmid⟩ := key m le_rfl
  refine ⟨τ, hpos hm, by rw [hτ, hy]; rfl, ?_⟩
  intro j hj hjτ z hz hTz
  have hzv := Internal.Quadrant.rotIter_vt hS j (pD π d) (pD_lt h.emb.lt hd) z hz
  obtain ⟨d0, hd0, hz0⟩ := hT2 z hzv.1 ⟨s.vt d, hVd, by rw [hzv.2, vt_pD h.emb.loc hd]⟩ hTz
  rcases hmid j hj hjτ z hz with h1 | ⟨i', w, hi1, hi2, hw, hzw⟩
  · exact h1 d0 hd0 hz0
  · have hwl : w < 2 * s.E.length := (Internal.Quadrant.rotIter_vt hs i' d hd w hw).1
    rw [hzw] at hTz
    exact hmin i' hi1 hi2 w hw
      ((hT1 w hwl (by rw [(Internal.Quadrant.rotIter_vt hs i' d hd w hw).2]; exact hVd)).1 hTz)

end KState

end BipolarBusemann

end
