module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1BLeave

/-!
# `h1`, Stage A: the old upper-left edges lie in `PrimeEdges` (packet H1-B)

* `fm_pos_of_old`: a face step of `M_{0,∞}` at time `n + τ` that consumes an old edge `e ≠ λ_n` of `T` has lower-left
  stubs in `M_{n,∞}` (`fm > 0`): otherwise it would consume only images of edges of the stage `τ` of `M_{n,∞}`, which
  are `λ_n` and new edges.
* `hall_UL`: **every old upper-left edge `e ≠ λ_n` of `T` is an edge of `PrimeEdges ξ n`** (it is consumed by a face
  with stubs, which is on the left of `β_n`).
* `lamn_mem_prime`: `λ_n ∈ PrimeEdges ξ n` when `β_n(1) = λ'_0`.
* `hall_of_jbeta_zero`: in that case all of `T.UL` is in `PrimeEdges ξ n`.

Correction to the plan: `λ_n ∈ PrimeEdges ξ n` fails in general when `β_n(1) ≠ λ'_0` (the face to the left of `λ'_0` is then
on the right of `β_n`), so `hall` as stated for all of `T.UL` holds exactly in the case `jbeta ξ n 0 = 0`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

theorem fm_pos_of_old {Z ζ' : ℕ → Step} {n : ℕ} (hζ : ∀ i, Z (n + i) = ζ' i)
    (hUR : (stageN Z n).UR = []) {τ x y e : ℕ} (hz : ζ' τ = Step.face x y)
    (he : e < (stageN Z n).E.length) (hne : e ≠ (stageN Z n).active)
    (hmem : e ∈ (newFace (stageN Z (n + τ)) x y).1) : 0 < fm (stageN ζ' τ) x := by
  by_contra hcon
  have hfm : fm (stageN ζ' τ) x = 0 := by omega
  obtain ⟨π, ψ, hV, hlam, -⟩ := embV_run_coh hζ τ
  obtain ⟨P, hP⟩ := hV.emb.ul
  have hmono := stageN_E_mono Z (show n ≤ n + τ by omega)
  have hk' : 0 < (stageN ζ' τ).UL.length :=
    List.length_pos_iff.2 (good_stageN ζ' τ).inv.wf.ne
  have hlen : (stageN Z (n + τ)).UL.length = P.length + (stageN ζ' τ).UL.length := by
    rw [hP]; simp
  have hx : x ≤ (stageN ζ' τ).UL.length - 1 := by
    unfold fm faceM at hfm; omega
  have hfj : fj (stageN Z (n + τ)) x = P.length + ((stageN ζ' τ).UL.length - 1 - x) := by
    unfold fj faceJ; rw [hlen]; omega
  rcases newFace_left hmem with h | h
  · rw [hP, hfj, List.drop_length_add_append] at h
    have h2 := List.mem_of_mem_drop h
    obtain ⟨e'', he'', rfl⟩ := List.mem_map.1 h2
    have hwf := (good_stageN ζ' τ).inv.wf
    obtain ⟨i, hi, hie⟩ := present_is_lam ζ' τ e'' (hwf.ul_lt _ he'') (hwf.ul _ he'')
    rw [← hie, hlam i hi] at he hne
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hne rfl
    · exact absurd he (not_lt.2 (lamId_new_east hUR i hpos))
  · omega

variable {ξ : ℤ → Step} {n : ℕ}

/-- **Every old upper-left edge other than `λ_n` is an edge of `M̂'`.** -/
theorem hall_UL (hc : CmpCtx ξ n) (hUR : (stageN (shiftSeq ξ 0) n).UR = [])
    (hUL : ∀ L : ℕ, ∀ᶠ a in Filter.atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    (hZl : ∀ c : ℤ, ∃ m, (ZwalkN (shiftSeq ξ 0) m).1 ≤ c) {e : ℕ}
    (he : e ∈ (stageN (shiftSeq ξ 0) n).UL) (hne : e ≠ (stageN (shiftSeq ξ 0) n).active) :
    e ∈ PrimeEdges ξ n := by
  classical
  set Z := shiftSeq ξ 0 with hZdef
  have hζ : ∀ i, Z (n + i) = shiftSeq ξ (n : ℤ) i := shiftSeq_west (ξ := ξ) n
  have helt : e < (stageN Z n).E.length := ul_lt_E (good_stageN Z n) he
  obtain ⟨k, hkn, hk1⟩ := ul_len_one_late hZl n
  -- `e` is not on the upper-left list of the stage `k`
  have hek : e ∉ (stageN Z k).UL := by
    intro h
    obtain ⟨a, ha⟩ : ∃ a, (stageN Z k).UL = [a] := List.length_eq_one_iff.1 hk1
    have h1 : e = a := by rw [ha] at h; simpa using h
    have h2 : a = lamId Z k := by
      have := (lengths_stageN Z k)
      unfold lamId KState.active; rw [ha]; rfl
    obtain ⟨i, rfl⟩ : ∃ i, k = n + i := ⟨k - n, by omega⟩
    have := lamId_new_east hUR i (by omega)
    omega
  have hex : ∃ s, e ∉ (stageN Z (n + s)).UL := ⟨k - n, by
    have : n + (k - n) = k := by omega
    rw [this]; exact hek⟩
  have hs0 := Nat.find_spec hex
  have hspos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h] at hs0; exact absurd he hs0
    · exact h
  obtain ⟨s1, hs1⟩ : ∃ s1, Nat.find hex = s1 + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hprev : e ∈ (stageN Z (n + s1)).UL := by
    by_contra hcon
    exact Nat.find_min hex (by omega) hcon
  rw [hs1] at hs0
  obtain ⟨x, y, hz, hmem⟩ := step_UL_leave Z hprev (by rw [show n + (s1 + 1) = n + s1 + 1 by omega] at hs0; exact hs0)
  have hz' : shiftSeq ξ (n : ℤ) s1 = Step.face x y := by rw [← hζ]; exact hz
  have hfm := fm_pos_of_old hζ hUR hz' helt hne hmem
  have hf := stub_face_left hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩ (hB_of_cmp hc) hUL hz' hfm
  refine ⟨_, ⟨s1 + 1, hf, rfl⟩, false, ?_⟩
  exact faceSide_newFace Z hz (right := false) hmem

/-- `λ_n ∈ PrimeEdges ξ n` when `β_n(1) = λ'_0` -/
theorem lamn_mem_prime (hc : CmpCtx ξ n) (h0 : jbeta ξ n 0 = 0) :
    (stageN (shiftSeq ξ 0) n).active ∈ PrimeEdges ξ n := by
  have hmem : lamId (shiftSeq ξ (n : ℤ)) (jbeta ξ n 0) ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)) :=
    betaE_mem_beta hc 0
  have := (side_iff_prime hc (jbeta ξ n 0)).1 (Or.inl hmem)
  rw [h0] at this
  exact this

/-- **`hall` in the case `β_n(1) = λ'_0`.** -/
theorem hall_of_jbeta_zero (hc : CmpCtx ξ n) (hUR : (stageN (shiftSeq ξ 0) n).UR = [])
    (hUL : ∀ L : ℕ, ∀ᶠ a in Filter.atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    (hZl : ∀ c : ℤ, ∃ m, (ZwalkN (shiftSeq ξ 0) m).1 ≤ c) (h0 : jbeta ξ n 0 = 0) :
    ∀ e ∈ (stageN (shiftSeq ξ 0) n).UL, e ∈ PrimeEdges ξ n := by
  intro e he
  by_cases hne : e = (stageN (shiftSeq ξ 0) n).active
  · rw [hne]; exact lamn_mem_prime hc h0
  · exact hall_UL hc hUR hUL hZl he hne

end BipolarBusemann.Internal.Section4

end
