module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43Ladder
public import BipolarBusemann.Frozen.Quadrant.tauK

/-!
# Lemma 4.3 (packet B1), left half: `τ_{-k} = T_k`

Deterministic statement for a step sequence `ζ` with `L` unbounded below: for every `k ≥ 0`,
`x_{-k}` exists, equals the tail of the active edge `λ_{T_k}`, is created exactly at the stage `T_k`
(`τ_{-k} = T_k` is the first time `x_{-k}` is a vertex of the stage map), and `tauK ζ (-k) = some T_k`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

theorem walkMin_attained (f : ℕ → ℤ) (n : ℕ) : ∃ j ≤ n, walkMin f n = f j := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty) f
  exact ⟨j, by simp at hj; omega, h⟩

theorem endId_face_new {ζ : ℕ → Step} {n x y : ℕ} (hz : ζ n = Step.face x y)
    (hm : 0 < KState.fm (stageN ζ n) x) : endId ζ (n + 1) false = (stageN ζ n).nv := by
  rw [endId_false_eq', stageN_face hz, KState.active_stepFace, KState.face_lam]
  simp [KState.faceLam, hm]

/-- For `k ≥ 1` the ladder time `T_k` is a face step creating `x_{-k}`. -/
theorem Tk_chunk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k : ℕ} (hk : 0 < k) :
    ∃ n0 x y, Tk ζ k = n0 + 1 ∧ ζ n0 = Step.face x y ∧ 0 < KState.fm (stageN ζ n0) x ∧
      westVtx ζ (LLn ζ (Tk ζ k)) = some (stageN ζ n0).nv ∧
      endId ζ (Tk ζ k) false = (stageN ζ n0).nv := by
  have hT := LLn_Tk hL k
  have hTpos : 0 < LLn ζ (Tk ζ k) := by
    have := (Tk_succ hL (k - 1)).2.1
    have h0 := LLn_Tk hL 0
    have := LLn_Tk_strictMono hL (show 0 < k by omega)
    simpa [Tk_zero, LLn_zero] using this
  obtain ⟨n0, x, y, h1, h2, h3, h4, h5⟩ := westVtx_chunk ζ hTpos (le_refl (LLn ζ (Tk ζ k)))
  have hle := LLn_mono ζ (show n0 + 1 ≤ Tk ζ k by omega)
  have hc : LLn ζ (n0 + 1) = LLn ζ (Tk ζ k) := by omega
  have hTe : Tk ζ k = n0 + 1 := by
    by_contra hne
    have hlt : n0 + 1 < Tk ζ k := by omega
    obtain ⟨j, hj, hw⟩ := walkMin_attained (Lw1 ζ) (n0 + 1)
    have h6 := LLn_eq ζ (n0 + 1)
    have h7 := Tk_strict hL hk j (by omega)
    omega
  have hm : 0 < KState.fm (stageN ζ n0) x := by
    have := LLn_face h2; omega
  refine ⟨n0, x, y, hTe, h2, hm, ?_, ?_⟩
  · rw [h5]; congr 2; omega
  · rw [hTe]; exact endId_face_new h2 hm

theorem westVtx_Tk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    westVtx ζ (LLn ζ (Tk ζ k)) = some (endId ζ (Tk ζ k) false) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Tk_zero, LLn_zero, westVtx]
  · obtain ⟨n0, x, y, -, -, -, h1, h2⟩ := Tk_chunk hL hk
    rw [h1, h2]

theorem xk_neg {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    xk ζ (-(k : ℤ)) = some (endId ζ (Tk ζ k) false) := by
  have : xk ζ (-(k : ℤ)) = xWest ζ k := by
    unfold xk
    have h1 : ¬ (0 : ℤ) < -(k : ℤ) := by omega
    simp [h1]
  rw [this, xWest_eq hL, westVtx_Tk hL]

/-- The stronger induction statement of the paper: `x_{-k}` is a vertex of `M_{0,n}` iff `T_k ≤ n`. -/
theorem xk_neg_first {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k n : ℕ) :
    endId ζ (Tk ζ k) false < (stageN ζ n).nv ↔ Tk ζ k ≤ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Tk_zero, Nat.zero_le, iff_true]
    have := endId_lt_nv ζ 0
    exact lt_of_lt_of_le this (nv_stageN_mono ζ (Nat.zero_le n))
  · obtain ⟨n0, x, y, hTe, hz, hm, -, h2⟩ := Tk_chunk hL hk
    rw [h2, hTe]
    constructor
    · intro h
      by_contra hc
      have := nv_stageN_mono ζ (show n ≤ n0 by omega)
      omega
    · intro h
      have := nv_stageN_mono ζ h
      have h3 : (stageN ζ (n0 + 1)).nv = (stageN ζ n0).nv + KState.fm (stageN ζ n0) x + y := by
        rw [stageN_face hz, KState.stepFace_nv]
      omega

theorem tauK_neg {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    tauK ζ (-(k : ℤ)) = some (Tk ζ k) := by
  classical
  unfold tauK
  have hx := xk_neg hL k
  have hex : ∃ n : ℕ, ∃ v, xk ζ (-(k : ℤ)) = some v ∧ endId ζ n false = v :=
    ⟨Tk ζ k, _, hx, rfl⟩
  rw [dif_pos hex]
  congr 1
  apply le_antisymm
  · exact Nat.find_min' hex ⟨_, hx, rfl⟩
  · by_contra hlt
    push_neg at hlt
    obtain ⟨v, hv1, hv2⟩ := Nat.find_spec hex
    rw [hx] at hv1
    have hv : v = endId ζ (Tk ζ k) false := (Option.some.inj hv1).symm
    have := (xk_neg_first hL k (Nat.find hex - 0)).not.mpr (by omega)
    have h3 := endId_lt_nv ζ (Nat.find hex)
    rw [hv2, hv] at h3
    simp only [Nat.sub_zero] at this
    exact this h3

end BipolarBusemann.Internal.Section4

end
