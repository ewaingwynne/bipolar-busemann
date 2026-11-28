module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18YMain
public import BipolarBusemann.Internal.Section4.Thm17Dist

/-!
# `prop_1_8_iii`: the edge `y_{k-1} → y_k` of `M_{0,∞}` (packet B12b)

For `ζ` with `L`, `R` unbounded below, the `n`-th edge `bedge ζ n` of the leftmost path `β_0` is an active edge from
`y_n = bvtx ζ n` to `y_{n+1} = bvtx ζ (n+1)` (`yVtx_eq_bvtx`, `bedge_leftOut`, `bedge_end`), hence a quiver edge of
`HalfPlane ζ` between any two representatives of `y_n`, `y_{n+1}`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver BipolarBusemann.Internal.Quadrant

/-- A quiver edge `a ⟶ b` of `HalfPlane ζ`, for any representatives `a`, `b` of the vertices `y_j`, `y_{j+1}`. -/
theorem p18b_hom {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {a b : HalfPlane ζ} {j : ℕ} (ha : yVtx ζ j = some (hpNat a)) (hb : yVtx ζ (j + 1) = some (hpNat b)) :
    Nonempty (a ⟶ b) := by
  have e1 : hpNat a = bvtx ζ j :=
    Option.some.inj (ha.symm.trans (yVtx_eq_bvtx hL hR j))
  have e2 : hpNat b = bvtx ζ (j + 1) :=
    Option.some.inj (hb.symm.trans (yVtx_eq_bvtx hL hR (j + 1)))
  refine ⟨⟨bedge ζ j, (leftOutHalf_spec ζ (bedge_leftOut hL j)).1, ?_, ?_⟩⟩
  · change edgeEnd ζ _ false = some (hpNat a)
    rw [e1]; exact (leftOutHalf_spec ζ (bedge_leftOut hL j)).2
  · change edgeEnd ζ _ true = some (hpNat b)
    rw [e2]; exact bedge_end hL hR j

end BipolarBusemann.Internal.Section4

end
