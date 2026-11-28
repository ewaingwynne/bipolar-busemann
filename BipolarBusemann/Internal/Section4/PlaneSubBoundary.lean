module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.LocalPhi
public import BipolarBusemann.Internal.KMSW.InvEast
public import BipolarBusemann.Internal.KMSW.FaceFields
public import BipolarBusemann.Internal.Infinite.EmbRun

/-!
# The head of `λ_0` is never an interior vertex of a half-plane stage (packet BH2, obstruction)

The lower-right boundary list `LR` of the stage `stageN ζ k` always contains the edge `0 = λ_0`
(`init.LR = [0]`, and `LR` only grows).  Hence the backward dart `1` of `λ_0` lies on the outer cycle of every
finite stage, and `¬ IntV (stageN ζ k) (head of λ_0)`.  Consequently the comparison "ball from interior"
(`ballCls_ksub_eq_of_loc`) cannot be applied with the half-plane stage `stageN (shiftSeq ξ n) k` as the small
stage for a ball of radius `≥ 1` around `λ_n`: the endpoint `λ_n^+` of the root edge is a boundary vertex of
every finite half-plane map.  (The tail `λ_0^-` is likewise on the outer cycle: via `UL` while `λ_0` is not
consumed, and as the head of the lowest new `LL` edge afterwards.)
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState

theorem LR_step_mono (s : KState) (t : Step) {e : ℕ} (he : e ∈ s.LR) : e ∈ (s.step t).LR := by
  cases t with
  | east =>
    cases hUR : s.UR with
    | nil =>
      obtain ⟨-, -, -, hLR, -⟩ := stepEast_nil_fields s hUR
      change e ∈ s.stepEast.LR
      rw [hLR]; exact List.mem_append_left _ he
    | cons f UR' =>
      obtain ⟨-, -, -, hLR, -⟩ := stepEast_cons_fields s f UR' hUR
      change e ∈ s.stepEast.LR
      rw [hLR]; exact he
  | face x y =>
    change e ∈ (s.stepFace x y).LR
    rw [stepFace_LR]; exact he

theorem zero_mem_LR_stageN (ζ : ℕ → Step) (k : ℕ) : 0 ∈ (stageN ζ k).LR := by
  induction k with
  | zero => simp [stageN, KState.init]
  | succ k ih => rw [stageN_succ]; exact LR_step_mono _ _ ih

/-- The head of `λ_0` is on the outer cycle of every finite half-plane stage. -/
theorem not_intV_head_lam_zero (ζ : ℕ → Step) (k : ℕ) :
    ¬ IntV (stageN ζ k) ((stageN ζ k).edge 0).head := by
  intro h
  have hmem : 1 ∈ (stageN ζ k).outerCycle := by
    unfold KState.outerCycle
    simp only [List.mem_append, List.mem_map, List.mem_reverse]
    exact Or.inl (Or.inr ⟨0, zero_mem_LR_stageN ζ k, rfl⟩)
  exact h 1 hmem (by simpa using vt_bwd (stageN ζ k) 0)

end BipolarBusemann.Internal.Section4

end
