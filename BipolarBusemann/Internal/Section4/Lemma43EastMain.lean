module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43East

/-!
# Lemma 4.3 (packet B1), right half: the dictionary

`lrEntry ζ k = lamId ζ η_k`, `eastVtx ζ k = λ_{η_k}^-`, `x_k = λ_{η_k}^-` and `tauK ζ k = some η_k`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

theorem eta_pos {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℕ} (hk : 0 < k) : 0 < eta ζ k := by
  rcases Nat.eq_zero_or_pos (eta ζ k) with h0 | h
  · have := eta_eq hR k
    rw [h0] at this
    simp [Rw2, ZwalkN] at this
    omega
  · exact h

/-- At `η_k` (`k ≥ 1`) the boundary `LR` gains the new east edge. -/
theorem eta_new {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℕ} (hk : 0 < k) :
    ∃ n, eta ζ k = n + 1 ∧ LRn ζ n = k ∧
      (stageN ζ (n + 1)).LR = (stageN ζ n).LR ++ [lamId ζ (n + 1)] ∧
      ((stageN ζ (n + 1)).edge (lamId ζ (n + 1))).head = (stageN ζ n).nv := by
  have hpos := eta_pos hR hk
  obtain ⟨n, hn⟩ : ∃ n, eta ζ k = n + 1 := ⟨eta ζ k - 1, by omega⟩
  have h1 := LRn_eta hR k
  have h2 := LRn_lt_eta hR (k := k) (n := n) (by omega)
  rcases LR_step_cases ζ n with h | ⟨h, -, -, h'⟩
  · exfalso
    rw [hn] at h1
    have : LRn ζ (n + 1) = LRn ζ n := by simp [LRn, h]
    omega
  · refine ⟨n, hn, ?_, h, h'⟩
    rw [hn] at h1
    have : LRn ζ (n + 1) = LRn ζ n + 1 := by simp [LRn, h]
    omega

theorem lrEntry_eta {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    lrEntry ζ k = some (lamId ζ (eta ζ k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [lrEntry_zero, eta_zero]
  · obtain ⟨n, hn, h1, h2, -⟩ := eta_new hR hk
    have hlt : k < LRn ζ (eta ζ k) := by rw [LRn_eta hR]; omega
    rw [lrEntry_eq ζ hlt]
    congr 1
    have hn' : (stageN ζ (eta ζ k)).LR = (stageN ζ n).LR ++ [lamId ζ (n + 1)] := by rw [hn]; exact h2
    simp only [hn'] at hlt ⊢
    rw [List.getElem_append_right (by simpa [LRn] using h1.le)]
    simp only [LRn] at h1
    simp [h1, hn]

theorem eastVtx_eta {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    eastVtx ζ k = some (endId ζ (eta ζ k) false) := by
  have hlt : k < (stageN ζ (eta ζ k)).LR.length := by
    have := LRn_eta hR k; simp only [LRn] at this; omega
  obtain ⟨e, he, hl, -, -, -, hv, -⟩ := rightBdy_stage (ζ := ζ) (n := eta ζ k) (t := k) hlt
  rw [lrEntry_eta hR] at hl
  have : e = lamId ζ (eta ζ k) := (Option.some.inj hl).symm
  rw [hv, this, endId_false_eq']
  rfl

theorem EastOut_iff {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (t : ℕ) : EastOut ζ t ↔ 1 ≤ t := by
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, _, eastVtx_eta hR t, ⟨eta ζ t, rfl⟩⟩

theorem count_EastOut {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) [DecidablePred (EastOut ζ)]
    (i : ℕ) : Nat.count (EastOut ζ) (i + 1) = i := by
  induction i with
  | zero => simp [Nat.count_succ, EastOut_iff hR]
  | succ i ih =>
    rw [Nat.count_succ, ih]
    simp [EastOut_iff hR]

theorem xEast_eq {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (i : ℕ) :
    xEast ζ i = some (endId ζ (eta ζ (i + 1)) false) := by
  classical
  unfold xEast
  have hex : ∃ t, EastOut ζ t ∧ Nat.count (EastOut ζ) t = i :=
    ⟨i + 1, (EastOut_iff hR _).mpr (by omega), count_EastOut hR i⟩
  rw [dif_pos hex]
  have hc : hex.choose = i + 1 :=
    Nat.count_injective (p := EastOut ζ) hex.choose_spec.1 ((EastOut_iff hR _).mpr (by omega))
      (hex.choose_spec.2.trans (count_EastOut hR i).symm)
  rw [hc, eastVtx_eta hR]

theorem xk_pos {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℕ} (hk : 0 < k) :
    xk ζ (k : ℤ) = some (endId ζ (eta ζ k) false) := by
  have h1 : 0 < (k : ℤ) := by omega
  unfold xk
  rw [if_pos h1]
  have : ((k : ℤ) - 1).toNat = k - 1 := by omega
  rw [this, xEast_eq hR]
  congr 4
  omega

theorem xk_zero (ζ : ℕ → Step) : xk ζ 0 = some (endId ζ 0 false) := by
  classical
  unfold xk
  simp only [lt_self_iff_false, if_false, neg_zero, Int.toNat_zero]
  unfold xWest
  have hW : WestOut ζ 0 := ⟨_, by simp [westVtx], ⟨0, rfl⟩⟩
  have hex : ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = 0 := ⟨0, hW, Nat.count_zero _⟩
  rw [dif_pos hex]
  have hc : hex.choose = 0 :=
    Nat.count_injective (p := WestOut ζ) hex.choose_spec.1 hW (hex.choose_spec.2.trans (Nat.count_zero _).symm)
  rw [hc]; simp [westVtx]

/-- The tail of the active edge `λ_n` is not the vertex `x_k` for `n < η_k`. -/
theorem endId_ne_eta {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k n : ℕ} (hk : 0 < k)
    (hn : n < eta ζ k) : endId ζ n false ≠ endId ζ (eta ζ k) false := by
  intro heq
  have hj := LRn_eta hR (k - 1)
  have hv := eastVtx_eta hR k
  by_cases hA : eta ζ (k - 1) ≤ n
  · -- `x_k` is the east end of `LR` at stage `n`, hence in `urV`, hence not the tail of `λ_n`
    have hge := LRn_mono ζ hA
    have hle := LRn_lt_eta hR hn
    have hlt : k - 1 < (stageN ζ n).LR.length := by simp only [LRn] at hge hj ⊢; omega
    obtain ⟨e, he, -, -, -, -, -, hv2, -, -⟩ := rightBdy_stage (ζ := ζ) (n := n) (t := k - 1) hlt
    rw [show k - 1 + 1 = k by omega] at hv2
    have hlast : (stageN ζ n).LR.getLast? = some e := by
      rw [List.getLast?_eq_getElem?]
      have : (stageN ζ n).LR.length - 1 = k - 1 := by simp only [LRn] at hle hge hj; omega
      rw [this]; exact he
    have hur : ∃ v, (KState.urV (stageN ζ n)).getLast? = some v := by
      cases h : (KState.urV (stageN ζ n)).getLast? with
      | some v => exact ⟨v, rfl⟩
      | none => simp [KState.urV] at h
    obtain ⟨v, hurv⟩ := hur
    have hhead := (qinv_stageN ζ n).lrend e v hlast hurv
    have hmem : v ∈ KState.urV (stageN ζ n) := List.mem_of_getLast? hurv
    have hvk : endId ζ (eta ζ k) false = v := by
      have := hv.symm.trans hv2
      rw [hhead] at this
      exact Option.some.inj this
    have hI := inv_stageN ζ n
    have hsp := hI.snk_pres (stageN ζ n).active (hI.wf.lt _ (by simp [hI.wf.active_mem]))
      (hI.wf.ul _ hI.wf.active_mem)
    rw [endId_false_eq'] at heq
    rw [hvk] at heq
    exact hsp (heq ▸ hmem)
  · -- `n < η_{k-1}`: `x_k` is a brand-new vertex created at `η_{k-1}`
    push Not at hA
    have hk1 : 0 < k - 1 := by
      rcases Nat.eq_zero_or_pos (k - 1) with h0 | h
      · rw [h0, eta_zero] at hA; omega
      · exact h
    obtain ⟨m, hm, -, -, hhead⟩ := eta_new hR hk1
    obtain ⟨e, he, hl, -, -, -, -, hv2, -⟩ := rightBdy_stage (ζ := ζ) (n := eta ζ (k - 1)) (t := k - 1)
      (by simp only [LRn] at hj; omega)
    rw [lrEntry_eta hR] at hl
    have hee : e = lamId ζ (eta ζ (k - 1)) := (Option.some.inj hl).symm
    rw [show k - 1 + 1 = k by omega] at hv2
    have hvk : endId ζ (eta ζ k) false = (stageN ζ m).nv := by
      have h1 := hv.symm.trans hv2
      have h2 := Option.some.inj h1
      rw [hee] at h2
      rw [h2, hm]
      exact hhead
    have hlt := endId_lt_nv ζ n
    have hmono := nv_stageN_mono ζ (show n ≤ m by omega)
    rw [hvk] at heq
    omega

theorem tauK_pos {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    tauK ζ (k : ℤ) = some (eta ζ k) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hx : xk ζ ((0 : ℕ) : ℤ) = some (endId ζ 0 false) := by simpa using xk_zero ζ
    unfold tauK
    have hex : ∃ n : ℕ, ∃ v, xk ζ ((0 : ℕ) : ℤ) = some v ∧ endId ζ n false = v := ⟨0, _, hx, rfl⟩
    rw [dif_pos hex, eta_zero]
    congr 1
    exact Nat.find_eq_zero _ |>.mpr ⟨_, hx, rfl⟩
  · have hx := xk_pos hR hk
    unfold tauK
    have hex : ∃ n : ℕ, ∃ v, xk ζ (k : ℤ) = some v ∧ endId ζ n false = v := ⟨eta ζ k, _, hx, rfl⟩
    rw [dif_pos hex]
    congr 1
    apply le_antisymm
    · exact Nat.find_min' hex ⟨_, hx, rfl⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨v, hv1, hv2⟩ := Nat.find_spec hex
      rw [hx] at hv1
      exact endId_ne_eta hR hk hlt (hv2.trans (Option.some.inj hv1).symm)

end BipolarBusemann.Internal.Section4

end
