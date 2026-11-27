module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.BetaLRHit
public import BipolarBusemann.Frozen.Infinite.lrTimes

/-!
# Lemma 2.13, boundaries: (R3), the lower-right boundary (packet IN4)
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

theorem zwalkN_R (ξ : ℤ → Step) (n : ℤ) (m : ℕ) :
    (ZwalkN (shiftSeq ξ n) m).2 = (Zwalk ξ (n + m)).2 - (Zwalk ξ n).2 := by
  rw [ZwalkN_shiftSeq, ← Zwalk_sub ξ (show n ≤ n + (m : ℤ) by omega)]
  simp

/-- The `i`-th edge of `LR (stage ξ n j)` is `λ_T`, `T` the first time with `R = -i`. -/
theorem lr_hit (ξ : ℤ → Step) (n : ℤ) :
    ∀ (j i : ℕ), i < (stage ξ n j).LR.length →
      ∃ T ≤ j, (stage ξ n j).LR[i]? = some (lamId (shiftSeq ξ n) T) ∧
        (ZwalkN (shiftSeq ξ n) T).2 = -(i : ℤ) ∧
        ∀ m < T, -(i : ℤ) < (ZwalkN (shiftSeq ξ n) m).2 := by
  intro j
  induction j with
  | zero =>
    intro i hi
    have : (stage ξ n 0).LR = [0] := by simp [stage, stageN, KState.init]
    rw [this] at hi ⊢
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    refine ⟨0, le_rfl, ?_, by simp [ZwalkN], fun m hm => absurd hm (by omega)⟩
    simp [bdy_lamId_zero]
  | succ j ih =>
    intro i hi
    set ζ := shiftSeq ξ n with hζ
    have hst : stage ξ n (j + 1) = (stageN ζ j).step (ζ j) := rfl
    have hold : ∀ i, i < (stage ξ n j).LR.length → ∃ T ≤ j + 1, (stage ξ n (j + 1)).LR[i]? =
        some (lamId ζ T) → True := fun _ _ => ⟨0, by omega, fun _ => trivial⟩
    clear hold
    -- the step
    cases hz : ζ j with
    | face x y =>
      have hLR : (stage ξ n (j + 1)).LR = (stage ξ n j).LR := by
        rw [hst, hz]; exact stepFace_LR _ x y
      rw [hLR] at hi ⊢
      obtain ⟨T, hT, h1, h2, h3⟩ := ih i hi
      exact ⟨T, by omega, h1, h2, h3⟩
    | east =>
      cases hUR : (stageN ζ j).UR with
      | cons e0 UR' =>
        have hLR : (stage ξ n (j + 1)).LR = (stage ξ n j).LR := by
          rw [hst, hz]; exact (stepEast_cons_fields _ e0 UR' hUR).2.2.2.1
        rw [hLR] at hi ⊢
        obtain ⟨T, hT, h1, h2, h3⟩ := ih i hi
        exact ⟨T, by omega, h1, h2, h3⟩
      | nil =>
        have hLR : (stage ξ n (j + 1)).LR = (stage ξ n j).LR ++ [(stageN ζ j).E.length] := by
          rw [hst, hz]; exact (stepEast_nil_fields _ hUR).2.2.2.1
        have hlam : lamId ζ (j + 1) = (stageN ζ j).E.length := by
          rw [lamId_succ, hz]; exact active_stepEast_nil hUR
        rw [hLR] at hi ⊢
        by_cases hi' : i < (stage ξ n j).LR.length
        · obtain ⟨T, hT, h1, h2, h3⟩ := ih i hi'
          refine ⟨T, by omega, ?_, h2, h3⟩
          rw [List.getElem?_append_left hi']; exact h1
        · have hiL : i = (stage ξ n j).LR.length := by
            have := List.length_append (as := (stage ξ n j).LR) (bs := [(stageN ζ j).E.length])
            simp only [List.length_singleton] at this
            omega
          -- lengths
          have hlen := lemma_2_7_lengths ξ n j
          obtain ⟨-, hlr, -, hur⟩ := hlen
          have hURl : (stage ξ n j).UR.length = 0 := by
            have : (stage ξ n j).UR = [] := hUR
            rw [this]; rfl
          rw [hURl] at hur
          have hzN : (ZwalkN ζ (j + 1)).2 = (ZwalkN ζ j).2 - 1 := by
            have hZ : ZwalkN ζ (j + 1) = ZwalkN ζ j + (ζ j).vec := bdy_ZwalkN_succ ζ j
            rw [hz] at hZ
            have := congrArg Prod.snd hZ
            simp only [Step.vec, Prod.snd_add] at this
            omega
          have hmin : ∀ m ≤ j, (Finset.Icc n (n + (j : ℤ))).inf' (Finset.nonempty_Icc.mpr (by omega))
              (fun j => (Zwalk ξ j).2) ≤ (Zwalk ξ (n + m)).2 := by
            intro m hm
            exact Finset.inf'_le (fun j => (Zwalk ξ j).2) (by rw [Finset.mem_Icc]; omega)
          have hR : ∀ m, (ZwalkN ζ m).2 = (Zwalk ξ (n + m)).2 - (Zwalk ξ n).2 := zwalkN_R ξ n
          have hLRl : ((stage ξ n j).LR.length : ℤ) = (Zwalk ξ n).2 - (Finset.Icc n (n + (j : ℤ))).inf'
              (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).2) + 1 := hlr
          refine ⟨j + 1, le_rfl, ?_, ?_, ?_⟩
          · rw [hiL, List.getElem?_append_right (by omega)]
            simp [hlam]
          · rw [hiL, hzN, hR j]
            have : (Zwalk ξ (n + (j : ℤ))).2 - (Finset.Icc n (n + (j : ℤ))).inf'
              (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).2) = 0 := by
              have h0 := hur
              simp only [Nat.cast_zero] at h0
              linarith
            omega
          · intro m hm
            rw [hiL, hR m]
            have := hmin m (by omega)
            omega

end BipolarBusemann

end
