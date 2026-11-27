module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Stage
public import BipolarBusemann.Internal.Quadrant.QInv

/-!
# Quadrant map: boundary lengths of the stages `stageN ζ k` and stability of the upper-left boundary

For a step sequence `ζ` whose first coordinate `L = (ZwalkN ζ ·).1` stays non-negative, the lower-left
boundary is empty and `|UL_k| = L(k) + 1` (Lemma 2.7(1)); if moreover `L(j) ≥ L(n)` for `j ≥ n`, the
first `L(n)` entries of the upper-left boundary stay.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem walkMin_eq_zero {f : ℕ → ℤ} (n : ℕ) (h0 : f 0 = 0) (h : ∀ j ≤ n, 0 ≤ f j) :
    walkMin f n = 0 := by
  unfold walkMin
  apply le_antisymm
  · exact (Finset.inf'_le f (by simp : 0 ∈ Finset.range (n + 1))).trans h0.le
  · exact Finset.le_inf' _ _ (fun j hj => h j (by simp at hj; omega))

theorem walkMin_eq_last {f : ℕ → ℤ} (n : ℕ) (h : ∀ j ≤ n, f n ≤ f j) : walkMin f n = f n := by
  unfold walkMin
  apply le_antisymm
  · exact Finset.inf'_le f (by simp)
  · exact Finset.le_inf' _ _ (fun j hj => h j (by simp at hj; omega))

theorem ZwalkN_succ (ζ : ℕ → Step) (k : ℕ) : ZwalkN ζ (k + 1) = ZwalkN ζ k + (ζ k).vec := by
  simp [ZwalkN, Finset.sum_range_succ]

theorem lengths_stageN (ζ : ℕ → Step) (k : ℕ) :
    (((stageN ζ k).LL.length : ℤ) = - walkMin (fun j => (ZwalkN ζ j).1) k) ∧
    (((stageN ζ k).UL.length : ℤ) = (ZwalkN ζ k).1 - walkMin (fun j => (ZwalkN ζ j).1) k + 1) ∧
    (((stageN ζ k).UR.length : ℤ) = (ZwalkN ζ k).2 - walkMin (fun j => (ZwalkN ζ j).2) k) := by
  have key := lemma_2_7_lengths_list ((List.range k).map ζ)
  rw [← stageN_eq_runSteps] at key
  have hlen : ((List.range k).map ζ).length = k := by simp
  rw [hlen] at key
  have hL : ∀ j ≤ k, Lw ((List.range k).map ζ) j = (ZwalkN ζ j).1 := by
    intro j hj; unfold Lw; rw [partSum_range _ _ _ hj]
  have hR : ∀ j ≤ k, Rw ((List.range k).map ζ) j = (ZwalkN ζ j).2 := by
    intro j hj; unfold Rw; rw [partSum_range _ _ _ hj]
  rw [walkMin_congr hL, walkMin_congr hR, hL k le_rfl, hR k le_rfl] at key
  exact ⟨key.1, key.2.2.1, key.2.2.2⟩

theorem lengths_nonneg {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (k : ℕ) :
    (stageN ζ k).LL = [] ∧ ((stageN ζ k).UL.length : ℤ) = (ZwalkN ζ k).1 + 1 := by
  obtain ⟨h1, h2, -⟩ := lengths_stageN ζ k
  have hm : walkMin (fun j => (ZwalkN ζ j).1) k = 0 :=
    walkMin_eq_zero k (by simp [ZwalkN]) (fun j _ => hL j)
  rw [hm] at h1 h2
  refine ⟨List.length_eq_zero_iff.mp (by omega), by omega⟩

/-- Stability of the first `L(n)` entries of the upper-left boundary. -/
theorem UL_stable {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {n : ℕ}
    (hB : ∀ j, n ≤ j → (ZwalkN ζ n).1 ≤ (ZwalkN ζ j).1) {i : ℕ} (hi : (i : ℤ) < (ZwalkN ζ n).1) :
    ∀ k, n ≤ k → (stageN ζ k).UL[i]? = (stageN ζ n).UL[i]? := by
  intro k hnk
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [← ih]
    have hlen := (lengths_nonneg hL k).2
    have hk1 := hB k hnk
    have hk2 := hB (k + 1) (by omega)
    have hsucc := ZwalkN_succ ζ k
    show ((stageN ζ k).step (ζ k)).UL[i]? = _
    cases hz : ζ k with
    | east =>
      show (stageN ζ k).stepEast.UL[i]? = _
      cases hUR : (stageN ζ k).UR with
      | nil =>
        rw [(KState.stepEast_nil_fields _ hUR).2.1, List.getElem?_append_left (by omega)]
      | cons e UR' =>
        rw [(KState.stepEast_cons_fields _ e UR' hUR).2.1, List.getElem?_append_left (by omega)]
    | face x y =>
      show ((stageN ζ k).stepFace x y).UL[i]? = _
      rw [KState.stepFace_UL]
      have hv : (Step.face x y).vec = (-(x : ℤ), (y : ℤ)) := rfl
      rw [hz, hv] at hsucc
      have hsucc1 := congrArg Prod.fst hsucc
      simp only [Prod.fst_add] at hsucc1
      have hnn := hL (k + 1)
      have hj : KState.fj (stageN ζ k) x = ((ZwalkN ζ k).1 - x).toNat := by
        unfold KState.fj KState.faceJ
        omega
      rw [List.getElem?_append_left (by simp [List.length_take]; omega), List.getElem?_take]
      split_ifs with hc
      · rfl
      · omega

end BipolarBusemann.Internal.Quadrant

end
