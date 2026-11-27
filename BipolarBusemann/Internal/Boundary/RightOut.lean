module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.StraddleBeta
public import BipolarBusemann.Internal.Infinite.PlaneConst
public import BipolarBusemann.Internal.LocalLimit.PropsInOut

/-!
# Lemma 2.15, right case: existence of the rightmost path (packet IN7, RO and reduction)

On `OscZ ξ ∩ VertexExh ξ`:
* `rightOutPlane ξ n true = some t'` with `n < t'` (from `betaR_ur` and `betaR_gt`);
* `rightOutPlane ξ j false = rightOutPlane ξ i true` for an `i` (the tail of `λ_j` is the head of
  some `λ_i`, by `exists_in`, and the plane selector only depends on the vertex id);
* hence `rightPathPlane ξ n p` is `some` for all `n`, `p`, and for `p = (j, false)` the path is
  `rightPathPlane ξ (n+1) p = rightPathPlane ξ n (t₀, true)`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust

theorem rightPathPlane_zero (ξ : ℤ → Step) (p : ℤ × Bool) :
    rightPathPlane ξ 0 p = rightOutPlane ξ p.1 p.2 := rfl

/-- RO for `σ = true`: the rightmost out edge at the head of `λ_n` exists and is later. -/
theorem rightOutPlane_true_some {ξ : ℤ → Step} (hO : OscZ ξ) (n : ℤ) :
    ∃ t, rightOutPlane ξ n true = some t ∧ n < t := by
  obtain ⟨t, h1, -⟩ := betaR_ur ξ hO n 0
  refine ⟨t, h1, betaR_gt hO n 1 t ?_⟩
  simpa [betaR] using h1

/-- The plane selector at the tail of `λ_j` equals the selector at the head of some `λ_i`. -/
theorem rightOutPlane_false_eq {ξ : ℤ → Step} (hV : VertexExh ξ) (j : ℤ) :
    ∃ i : ℤ, rightOutPlane ξ j false = rightOutPlane ξ i true := by
  obtain ⟨a₀, k₀, h1, h2, hint⟩ := hV j false
  have ht : (j - a₀).toNat ≤ k₀ := by omega
  obtain ⟨i, hi, hie⟩ := Internal.LocalLimit.PropsInOut.exists_in (shiftSeq ξ a₀) ht false hint
  refine ⟨a₀ + i, ?_⟩
  have hidx : (a₀ + (i : ℤ) - a₀).toNat = i := by omega
  have hint' : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (a₀ + (i : ℤ) - a₀).toNat true) := by
    rw [hidx, hie]; exact hint
  rw [rightOutPlane_eq_of_interior ξ j false h1 ht hint,
    rightOutPlane_eq_of_interior ξ (a₀ + i) true (by omega) (by omega) hint']
  unfold selTime
  rw [hidx, hie]

theorem rightOutPlane_isSome {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (j : ℤ) (σ : Bool) :
    ∃ t, rightOutPlane ξ j σ = some t := by
  cases σ with
  | true => obtain ⟨t, h, -⟩ := rightOutPlane_true_some hO j; exact ⟨t, h⟩
  | false =>
    obtain ⟨i, hi⟩ := rightOutPlane_false_eq hV j
    obtain ⟨t, h, -⟩ := rightOutPlane_true_some hO i
    exact ⟨t, hi.trans h⟩

theorem rightPathPlane_true_some {ξ : ℤ → Step} (hO : OscZ ξ) (n : ℕ) (t : ℤ) :
    ∃ t', rightPathPlane ξ n (t, true) = some t' := by
  obtain ⟨t', h, -⟩ := betaR_ur ξ hO t n
  exact ⟨t', h⟩

theorem rightPathPlane_succ_false {ξ : ℤ → Step} {j t₀ : ℤ} (h : rightOutPlane ξ j false = some t₀)
    (n : ℕ) : rightPathPlane ξ (n + 1) (j, false) = rightPathPlane ξ n (t₀, true) := by
  change (rightOutPlane ξ j false).bind _ = _
  rw [h]; rfl

/-- The rightmost paths are defined forever. -/
theorem rightPathPlane_isSome {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (n : ℕ)
    (p : ℤ × Bool) : (rightPathPlane ξ n p).isSome := by
  obtain ⟨j, σ⟩ := p
  cases σ with
  | true =>
    obtain ⟨t', h⟩ := rightPathPlane_true_some hO n j
    rw [h]; rfl
  | false =>
    obtain ⟨t₀, h0⟩ := rightOutPlane_isSome hO hV j false
    cases n with
    | zero => rw [rightPathPlane_zero]; simp [h0]
    | succ n =>
      obtain ⟨t', h⟩ := rightPathPlane_true_some hO n t₀
      rw [rightPathPlane_succ_false h0, h]; rfl

/-- Reduction to `σ = true`: every rightmost path is, up to the shift `c ≤ 1`, the path from a
head `(t₀, true)`. -/
theorem rightPathPlane_reduce {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (p : ℤ × Bool) :
    ∃ (c : ℕ) (t₀ : ℤ), ∀ n : ℕ, rightPathPlane ξ (c + n) p = rightPathPlane ξ n (t₀, true) := by
  obtain ⟨j, σ⟩ := p
  cases σ with
  | true => exact ⟨0, j, fun n => by rw [Nat.zero_add]⟩
  | false =>
    obtain ⟨t₀, h0⟩ := rightOutPlane_isSome hO hV j false
    exact ⟨1, t₀, fun n => by rw [Nat.add_comm]; exact rightPathPlane_succ_false h0 n⟩

end BipolarBusemann

end
