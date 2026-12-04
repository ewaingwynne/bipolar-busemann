module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412RIdx
public import BipolarBusemann.Internal.Section4.BR2QDict
public import BipolarBusemann.Internal.Section4.CompareStart
public import BipolarBusemann.Internal.Section4.BdDictFinal2

/-!
# `HGReindex` (packet T6bF-2), part R2: the east boundary dictionary

For `ζ'` with `L`, `R` unbounded below and `ẑ = Zhat ζ'` (the quadrant map):

* `hR_Zhat`: `R̂` is unbounded below (the lower-right boundaries have the same length, `DictB.LR`);
* `jdict_eta_Zhat`: the `m`-th east time of the quadrant `η̂_m` is the `m`-th east time of `ζ'` after the dictionary,
  `jdict ζ' η̂_m = η_m(ζ')`.

For `n = η_1(ζ₀) = τ_1`, `ζ₀ = shiftSeq ξ 0`, `ζ' = shiftSeq ξ n`:

* `hat_east_dict`: for every `j`, `x̂_j` of the quadrant is a reachable vertex `a` of `M(ẑ)` and
  `x_{j+1}(ζ₀) = hatToHalf0 a` (the vertex dictionary of the index shift `+1`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk

/-- `R̂` is unbounded below. -/
theorem hR_Zhat {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) :
    ∀ c : ℤ, ∃ t, Rw2 (Zhat ζ) t ≤ c := by
  intro c
  set m : ℕ := (-c).toNat + 1 with hm
  obtain ⟨ι, ν, hd, -⟩ := canonQ_all hL hR (eta ζ m)
  have hlen := congrArg List.length hd.LR
  rw [List.length_map] at hlen
  have h1 : LRn ζ (eta ζ m) = m + 1 := LRn_eta hR m
  have h2 : LRn (Zhat ζ) (nS ζ (eta ζ m)) = m + 1 := by
    have : (stageN ζ (eta ζ m)).LR.length = m + 1 := h1
    change (stageN (Zhat ζ) (nS ζ (eta ζ m))).LR.length = m + 1
    omega
  have h3 := LRn_eq (Zhat ζ) (nS ζ (eta ζ m))
  rw [h2] at h3
  obtain ⟨j, -, hj⟩ := walkMin_attained (Rw2 (Zhat ζ)) (nS ζ (eta ζ m))
  refine ⟨j, ?_⟩
  rw [← hj]
  have : ((m + 1 : ℕ) : ℤ) = -walkMin (Rw2 (Zhat ζ)) (nS ζ (eta ζ m)) + 1 := h3
  push_cast at this
  omega

/-- **The east times of the quadrant.** -/
theorem jdict_eta_Zhat {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (m : ℕ) : jdict ζ (eta (Zhat ζ) m) = eta ζ m := by
  have hRz := hR_Zhat hL hR
  obtain ⟨k0, hk0⟩ := nS_unbounded hL hR (eta (Zhat ζ) m)
  set k := max k0 (eta ζ m) with hk
  obtain ⟨ι, ν, hd, hC⟩ := canonQ_all hL hR k
  have hEk : eta (Zhat ζ) m ≤ nS ζ k := le_trans hk0 (nS_mono ζ (le_max_left _ _))
  have hlenS : m < (stageN ζ k).LR.length := by
    have h1 := LRn_eta hR m
    have h2 : LRn ζ (eta ζ m) ≤ LRn ζ k := LRn_mono ζ (le_max_right k0 (eta ζ m))
    have : LRn ζ k = (stageN ζ k).LR.length := rfl
    omega
  have hlenS' : m < (stageN (Zhat ζ) (nS ζ k)).LR.length := by
    have := congrArg List.length hd.LR
    rw [List.length_map] at this
    omega
  have e1 := lrEntry_eq ζ hlenS
  rw [lrEntry_eta hR] at e1
  have e2 := lrEntry_eq (Zhat ζ) hlenS'
  rw [lrEntry_eta hRz] at e2
  have e1' : (stageN ζ k).LR[m] = lamId ζ (eta ζ m) := (Option.some.inj e1).symm
  have e2' : (stageN (Zhat ζ) (nS ζ k)).LR[m] = lamId (Zhat ζ) (eta (Zhat ζ) m) := (Option.some.inj e2).symm
  have e3 : (stageN ζ k).LR[m] = ι ((stageN (Zhat ζ) (nS ζ k)).LR[m]) := by
    have := hd.LR
    simp only [this, List.getElem_map]
  rw [e1', e2', hC _ hEk] at e3
  exact (KState.lamId_inj ζ e3).symm

variable {ξ : ℤ → Step} {n : ℕ}

/-- **The east boundary dictionary.**  For `n = τ_1`, the vertex `x̂_j` of the quadrant `M̂_{n,∞}` is a reachable
vertex `a`, and `x_{j+1}` of `M_{0,∞}` is its image. -/
theorem hat_east_dict (hc : CmpCtx ξ n) (hn : n = eta (shiftSeq ξ 0) 1) (j : ℕ) :
    ∃ a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))), HatReach ξ n a ∧
      xk (Zhat (shiftSeq ξ (n : ℤ))) (j : ℤ) = some a.1 ∧
      xk (shiftSeq ξ 0) ((j : ℤ) + 1) = some (hatToHalf0 ξ n a).1 := by
  have hR0 := hR_of_oscZ hc.hO
  have hRz := hR_Zhat hc.hL hc.hR
  have hreach : ∀ j : ℕ, HatReach ξ n (usedEnd ξ n (eta (Zhat (shiftSeq ξ (n : ℤ))) j) false) := by
    intro j
    induction j with
    | zero => rw [eta_zero]; exact hatReach_root hc
    | succ j ih =>
      have h1 := hatReach_head hc ih rfl
      have h2 : endId (Zhat (shiftSeq ξ (n : ℤ))) (eta (Zhat (shiftSeq ξ (n : ℤ))) j) true =
          endId (Zhat (shiftSeq ξ (n : ℤ))) (eta (Zhat (shiftSeq ξ (n : ℤ))) (j + 1)) false := by
        have e1 := eastVtx_eta hRz (j + 1)
        have e2 : eastVtx (Zhat (shiftSeq ξ (n : ℤ))) (j + 1) =
            some (endId (Zhat (shiftSeq ξ (n : ℤ))) (eta (Zhat (shiftSeq ξ (n : ℤ))) j) true) := by
          change (lrEntry (Zhat (shiftSeq ξ (n : ℤ))) j).bind _ = _
          rw [lrEntry_eta hRz, Option.bind_some, edgeEnd_lamId]
        exact Option.some.inj (e2.symm.trans e1)
      have h3 : usedEnd ξ n (eta (Zhat (shiftSeq ξ (n : ℤ))) (j + 1)) false =
          usedEnd ξ n (eta (Zhat (shiftSeq ξ (n : ℤ))) j) true := Subtype.ext h2.symm
      rw [h3]; exact h1
  refine ⟨usedEnd ξ n (eta (Zhat (shiftSeq ξ (n : ℤ))) j) false, hreach j, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [eta_zero]; exact xk_zero _
    · exact xk_pos hRz hj
  · have h1 : xk (shiftSeq ξ 0) (((j + 1 : ℕ) : ℤ)) = some (endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (j + 1)) false) :=
      xk_pos hR0 (Nat.succ_pos j)
    rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, h1]
    rw [hatToHalf0_endId hc _ (eta (Zhat (shiftSeq ξ (n : ℤ))) j) false rfl,
      jdict_eta_Zhat hc.hL hc.hR j, eta_shift_succ hR0 hn hc.hR j]
    rfl

end BipolarBusemann.Internal.Section4

end
