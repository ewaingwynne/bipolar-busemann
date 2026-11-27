module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Stage
public import BipolarBusemann.Internal.KMSW.Main
public import BipolarBusemann.Internal.Infinite.StageSel
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.planeEdgeTime
public import BipolarBusemann.Frozen.Infinite.ulTimes
public import BipolarBusemann.Frozen.Infinite.lrTimes

/-!
# Lemma 2.13, boundaries: deterministic stage facts (packet IN1-a)

The conjuncts (B1), (B2), (R1), (R2), (L2) of `lemma_2_13_boundaries`, each proved for every start,
with no probability: monotonicity of the lower-left and lower-right boundaries (Lemma 2.7 (2)), the
initial edge `λ_n` is never lower-left, and the active edge is the last edge of `UL` and (via the
initial edge) a member of every `LR`.
-/

@[expose] public section

namespace BipolarBusemann

open KState

theorem bdy_lamId_zero (ζ : ℕ → Step) : lamId ζ 0 = 0 := by
  simp [lamId, stageN, KState.init, active]

/-- (B1): the lower-left boundaries `∂^L M_{n,j}` increase with `j`. -/
theorem bdy_B1 (ξ : ℤ → Step) (n : ℤ) :
    Monotone (fun j : ℕ => {e : ℕ | e ∈ (stage ξ n j).LL}) := fun _ _ h _ he =>
  (lemma_2_7_mono ξ n h).1.subset he

/-- (B2): the edge `λ_n` is not lower-left in any stage. -/
theorem bdy_B2 (ξ : ℤ → Step) (n : ℤ) :
    ∀ j : ℕ, lamId (shiftSeq ξ n) 0 ∉ (stage ξ n j).LL := by
  intro j h
  have hm := (inv_stage ξ n j).wf.ll _ h
  have hp := stageN_present (shiftSeq ξ n) (Nat.zero_le j) (lamId_lt (shiftSeq ξ n) 0)
    (lamId_present (shiftSeq ξ n) 0)
  have : (stage ξ n j).edge (lamId (shiftSeq ξ n) 0) =
      (stageN (shiftSeq ξ n) j).edge (lamId (shiftSeq ξ n) 0) := rfl
  rw [this, hp] at hm
  exact absurd hm (by simp)

/-- (R1): the lower-right boundaries `∂^R M_{n,j}` (as time sets) increase with `j`. -/
theorem bdy_R1 (ξ : ℤ → Step) (n : ℤ) :
    ∀ j j' : ℕ, j ≤ j' → lrTimes ξ n j ⊆ lrTimes ξ n j' := by
  intro j j' h t ht
  obtain ⟨e, he, hpt⟩ := ht
  refine ⟨e, (lemma_2_7_mono ξ n h).2.subset he, ?_⟩
  unfold planeEdgeTime at hpt ⊢
  cases hk : edgeTime (shiftSeq ξ n) j e with
  | none => rw [hk] at hpt; simp at hpt
  | some i =>
    rw [hk] at hpt
    rw [edgeTime_mono _ hk h]
    exact hpt

/-- The initial edge belongs to every lower-right boundary. -/
theorem zero_mem_LR (ξ : ℤ → Step) (n : ℤ) (j : ℕ) : 0 ∈ (stage ξ n j).LR := by
  have := (lemma_2_7_mono ξ n (Nat.zero_le j)).2.subset
  exact this (by simp [stage, stageN, KState.init])

/-- (R2): every non-empty `∂^R M_{n,j}` contains `λ_n` (in fact every one does). -/
theorem bdy_R2 (ξ : ℤ → Step) (n : ℤ) :
    ∀ j : ℕ, (lrTimes ξ n j).Nonempty → n ∈ lrTimes ξ n j := by
  intro j _
  refine ⟨0, zero_mem_LR ξ n j, ?_⟩
  have h0 := edgeTime_lamId (shiftSeq ξ n) (Nat.zero_le j)
  rw [bdy_lamId_zero] at h0
  simp [planeEdgeTime, h0]

/-- The active edge of `stage ξ a k` is its last upper-left edge, with time `a + k`. -/
theorem active_mem_ulTimes (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : a + k ∈ ulTimes ξ a k := by
  refine ⟨(stage ξ a k).active, (inv_stage ξ a k).wf.active_mem, ?_⟩
  have h0 := edgeTime_lamId (shiftSeq ξ a) (le_refl k)
  have : lamId (shiftSeq ξ a) k = (stage ξ a k).active := rfl
  rw [← this]
  simp [planeEdgeTime, h0]

/-- (L2): every non-empty `∂^L M_{-j,n}` contains `λ_n`. -/
theorem bdy_L2 (ξ : ℤ → Step) (n : ℤ) :
    ∀ a : ℤ, a ≤ n → (ulTimes ξ a (n - a).toNat).Nonempty → n ∈ ulTimes ξ a (n - a).toNat := by
  intro a han _
  have := active_mem_ulTimes ξ a (n - a).toNat
  have e : a + ((n - a).toNat : ℤ) = n := by omega
  rwa [e] at this

end BipolarBusemann

end
