module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaLDiff
public import BipolarBusemann.Internal.Boundary.SubmapFaces
public import BipolarBusemann.Internal.Boundary.StraddleBeta

/-!
# Lemma 4.2 helpers (packet B2-pre): `β_m^L \ β_n^L` is an initial segment

`betaL_segment`: for `n ≤ m`, the edges of `β_m^L` not on `β_n^L` form an initial segment
`β_m^L[1, k]` of `β_m^L`, with times in `[n, m)`.
-/

@[expose] public section

namespace BipolarBusemann

open Filter BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The edges of `β_m^L` strictly before `n` lie on `β_n^L`. -/
theorem betaL_ge_of_not_mem {ξ : ℤ → Step} (hO : OscZ ξ) {n m : ℤ} (hnm : n ≤ m) {i : ℕ+} {t : ℤ}
    (hi : betaL ξ m i = some t) (hn : ¬ ∃ j : ℕ+, betaL ξ n j = some t) : n ≤ t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO t
  obtain ⟨h1, h2, -, -⟩ := time_dictionary hL hR
  have hm : t ∈ pathTimes ξ m := Or.inr (Or.inl ⟨i, hi⟩)
  obtain ⟨-, hmj⟩ := (straddle_iff hO m t jL jR hL hR).mpr hm
  have hP := (straddle_iff hO n t jL jR hL hR).mp ⟨by omega, by omega⟩
  rcases hP with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
  · omega
  · exact hn ⟨k, hk⟩
  · have := betaR_gt hO n k t hk; omega

/-- (R-L4) the segment used by Lemma 4.2: `β^L_m \ β^L_n` is the initial segment `β^L_m[1, k]`,
with times in `[n, m)`. -/
theorem betaL_segment {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) {n m : ℤ} (hnm : n ≤ m) :
    ∃ k : ℕ, (∀ i : ℕ+, (∃ j : ℕ+, ∃ t, betaL ξ m i = some t ∧ betaL ξ n j = some t) ↔ k < (i : ℕ)) ∧
      (∀ i : ℕ+, (i : ℕ) ≤ k → ∃ t, betaL ξ m i = some t ∧ n ≤ t ∧ t < m) := by
  classical
  set M : ℕ+ → Prop := fun i => ∃ j : ℕ+, ∃ t, betaL ξ m i = some t ∧ betaL ξ n j = some t with hM
  -- upward closure
  have hup : ∀ i i' : ℕ+, i ≤ i' → M i → M i' := by
    intro i i' hii' ⟨j, t, h1, h2⟩
    rcases eq_or_lt_of_le hii' with rfl | hlt
    · exact ⟨j, t, h1, h2⟩
    · have hlt' : (i : ℕ) < i' := by exact_mod_cast hlt
      let c : ℕ+ := ⟨(i' : ℕ) - i, by omega⟩
      have hc : i + c = i' := PNat.eq (by rw [PNat.add_coe]; show (i : ℕ) + ((i' : ℕ) - i) = _; omega)
      have := betaL_tail_eq ξ h1 h2 c
      rw [hc] at this
      obtain ⟨t', ht'⟩ := bdy_B4 ξ hO m i'
      exact ⟨j + c, t', ht', by rw [← this]; exact ht'⟩
  have hex : ∃ k : ℕ, ∀ i : ℕ+, k < (i : ℕ) → M i := by
    refine ⟨(m - n).toNat, fun i hi => ?_⟩
    obtain ⟨t, ht⟩ := bdy_B4 ξ hO m i
    obtain ⟨j, hj⟩ := betaL_mem_of_large hO hnm hi ht
    exact ⟨j, t, ht, hj⟩
  set k := Nat.find hex with hk
  have hk1 : ∀ i : ℕ+, k < (i : ℕ) → M i := Nat.find_spec hex
  have hiff : ∀ i : ℕ+, M i ↔ k < (i : ℕ) := by
    intro i
    refine ⟨fun hMi => ?_, hk1 i⟩
    by_contra hle
    push Not at hle
    have hkpos : 0 < k := lt_of_lt_of_le i.pos hle
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    push Not at hmin
    obtain ⟨i0, hi0, hi0'⟩ := hmin
    have hi0k : (i0 : ℕ) ≤ k := by
      by_contra h; exact hi0' (hk1 i0 (by omega))
    have hk' : M ⟨k, hkpos⟩ := hup i ⟨k, hkpos⟩ (by exact_mod_cast hle) hMi
    have : i0 = ⟨k, hkpos⟩ := PNat.eq (by simp; omega)
    rw [this] at hi0'
    exact hi0' hk'
  refine ⟨k, hiff, fun i hi => ?_⟩
  obtain ⟨t, ht⟩ := bdy_B4 ξ hO m i
  refine ⟨t, ht, ?_, betaL_lt hO m i t ht⟩
  refine betaL_ge_of_not_mem hO hnm ht fun ⟨j, hj⟩ => ?_
  have := (hiff i).mp ⟨j, t, ht, hj⟩
  omega

end BipolarBusemann

end
