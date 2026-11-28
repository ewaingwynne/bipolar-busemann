module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaLOut
public import BipolarBusemann.Frozen.Infinite.leftPathPlane

/-!
# Lemma 4.2 helpers (packet B2-pre): existence of the forward leftmost path

On `VertexExh ξ` every vertex of the whole-plane map is interior in some stage, so `leftOutPlane` is
defined everywhere (`leftOutPlane_isSome`), hence the forward leftmost path `leftPathPlane` exists
(`leftPathPlane_isSome`).  Purely deterministic; no oscillation hypothesis is needed.
-/

@[expose] public section

namespace BipolarBusemann

open KState BipolarBusemann.Internal.LocalLimit.Ball

theorem leftOutPlane_isSome {ξ : ℤ → Step} (hV : VertexExh ξ) (j : ℤ) (σ : Bool) :
    ∃ t, leftOutPlane ξ j σ = some t := by
  obtain ⟨a₀, k₀, h1, h2, hint⟩ := hV j σ
  have ht : (j - a₀).toNat ≤ k₀ := by omega
  obtain ⟨e, i, he, hi⟩ := leftOut_exists_of_interior (shiftSeq ξ a₀) ht σ hint
  refine ⟨a₀ + (i : ℤ), ?_⟩
  rw [leftOutPlane_eq_of_interior ξ j σ h1 ht hint]
  unfold selTime
  change (((stageN (shiftSeq ξ a₀) k₀).leftOut (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)).bind
    fun e => (edgeTime (shiftSeq ξ a₀) k₀ e).map fun i => a₀ + (i : ℤ)) = _
  rw [he]
  simp [hi]

/-- (R-L5) existence of the forward leftmost path (replaces the isSome conjuncts of
`lemma_2_15_left`).  The design's `OscZ` hypothesis is not needed. -/
theorem leftPathPlane_isSome {ξ : ℤ → Step} (hV : VertexExh ξ) (n : ℕ) (p : ℤ × Bool) :
    (leftPathPlane ξ n p).isSome := by
  induction n generalizing p with
  | zero =>
    obtain ⟨t, ht⟩ := leftOutPlane_isSome hV p.1 p.2
    change (leftOutPlane ξ p.1 p.2).isSome = true
    rw [ht]; rfl
  | succ n ih =>
    obtain ⟨t, ht⟩ := leftOutPlane_isSome hV p.1 p.2
    change ((leftOutPlane ξ p.1 p.2).bind fun t => leftPathPlane ξ n (t, true)).isSome = true
    rw [ht]
    exact ih (t, true)

end BipolarBusemann

end
