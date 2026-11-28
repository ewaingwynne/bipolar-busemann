module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm16Main
public import BipolarBusemann.Internal.Section4.Thm17Dist

/-!
# `thm_1_7_iii`: the edge `x_{k-1} → x_k` of `M_{0,∞}` (packet III, `thm17_iii_det`)

For `k ≥ 1`, the edge `λ_{η_{k-1}}` of the lower-right boundary `{λ_0} ∪ β_0^R` goes from `x_{k-1}` to `x_k`
(`lemma_4_3_right`: `λ_{τ_k}` is the `k`-th lower-right boundary edge, `eastVtx`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant Filter

/-- `x_j = λ_{η_j}^-` for all `j ≥ 0` (the case `j = 0` is `x_0 = λ_0^-`, `η_0 = 0`). -/
theorem t17_xk_nat {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (j : ℕ) :
    xk ζ (j : ℤ) = some (endId ζ (eta ζ j) false) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.cast_zero, xk_zero, eta_zero]
  · exact xk_pos hR hj

/-- **`thm17_iii_det`.**  The edge `λ_{η_{k-1}}` goes from `x_{k-1}` to `x_k`, for `k ≥ 1`. -/
theorem t17_edge {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (j : ℕ) :
    IsActiveEdge ζ (lamId ζ (eta ζ j)) ∧
      edgeEnd ζ (lamId ζ (eta ζ j)) false = some (endId ζ (eta ζ j) false) ∧
      edgeEnd ζ (lamId ζ (eta ζ j)) true = some (endId ζ (eta ζ (j + 1)) false) := by
  refine ⟨⟨_, rfl⟩, edgeEnd_lamId ζ _ false, ?_⟩
  have h1 := eastVtx_eta hR (j + 1)
  have h2 : eastVtx ζ (j + 1) = edgeEnd ζ (lamId ζ (eta ζ j)) true := by
    change (lrEntry ζ j).bind (fun e => edgeEnd ζ e true) = _
    rw [lrEntry_eta hR]
    rfl
  rw [← h2, h1]

/-- A quiver edge `u (k-1) ⟶ u k` of `HalfPlane ζ`, for any family `u` of the vertices `x_k`. -/
theorem t17_hom {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {u : ℤ → HalfPlane ζ}
    (hu : ∀ k : ℤ, xk ζ k = some (hpNat (u k))) (j : ℕ) :
    Nonempty ((u (j : ℤ)) ⟶ (u ((j + 1 : ℕ) : ℤ))) := by
  obtain ⟨h1, h2, h3⟩ := t17_edge hR j
  have e1 : hpNat (u (j : ℤ)) = endId ζ (eta ζ j) false :=
    Option.some.inj ((hu _).symm.trans (t17_xk_nat hR j))
  have e2 : hpNat (u ((j + 1 : ℕ) : ℤ)) = endId ζ (eta ζ (j + 1)) false :=
    Option.some.inj ((hu _).symm.trans (t17_xk_nat hR (j + 1)))
  exact ⟨⟨lamId ζ (eta ζ j), h1, by
    change edgeEnd ζ _ false = some (hpNat (u (j : ℤ)))
    rw [h2, e1], by
    change edgeEnd ζ _ true = some (hpNat (u ((j + 1 : ℕ) : ℤ)))
    rw [h3, e2]⟩⟩

end BipolarBusemann.Internal.Section4

end
