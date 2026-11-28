module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18YCore
public import BipolarBusemann.Internal.Section4.Lemma413Beta
public import BipolarBusemann.Internal.Section4.Lemma43EastMain

/-!
# Proposition 1.8, existence along `y_k` (packet B12a), part 2: the vertices `y_k`

* `yVtx_eq_bvtx`: for `ζ` with `L`, `R` unbounded below, the vertices `y_k = yVtx ζ k`, `k ≥ 0`, all exist and
  are the vertices `bvtx ζ k` of the leftmost path `β_0` (Lemma 4.13 Property 2);
* `yVtx_tail`: each `y_k` is the tail `λ_m^-` of an active edge (the next edge of `β_0`);
* `ae_y_vtx`: almost surely, with `ζ = shiftSeq ξ 0`, every `y_k` exists, is a vertex of `M̂_{0,∞}` reachable from
  its root, and is a tail `λ_m^-`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

theorem y_bvtx_zero_eq {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) : bvtx ζ 0 = endId ζ 0 false := by
  obtain ⟨z0, Z, A, Lb, -, hZ, ht, -, -⟩ := Zblk_spec hL 0
  have : bedge ζ 0 = z0 := by unfold bedge; simp only [bst]; rw [hZ]; rfl
  unfold bvtx
  rw [this]
  simp only [bst]
  rw [ht, NRk_zero]

/-- The vertices `y_k` of the leftmost path `β_0` exist and are the vertices `bvtx ζ k`. -/
theorem yVtx_eq_bvtx {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (k : ℕ) : yVtx ζ k = some (bvtx ζ k) := by
  induction k with
  | zero => simp [yVtx, leftVtxHalf, y_bvtx_zero_eq hL]
  | succ k ih =>
    have h1 : leftVtxHalf ζ (endId ζ 0 false) k = some (bvtx ζ k) := ih
    simp only [yVtx, leftVtxHalf, h1, Option.bind_some, bedge_leftOut hL k, bedge_end hL hR k]

/-- Each `y_k` is the tail of an active edge. -/
theorem yVtx_tail {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ∃ m : ℕ, bvtx ζ k = endId ζ m false := by
  obtain ⟨⟨m, hm⟩, htail⟩ := leftOutHalf_spec ζ (bedge_leftOut hL k)
  rw [← hm, edgeEnd_lamId] at htail
  exact ⟨m, (Option.some.inj htail).symm⟩

/-- Almost surely, the vertices `y_k` exist, are vertices of `M̂_{0,∞}`, and are tails of active edges. -/
theorem ae_y_vtx (W : Weights) : ∀ᵐ ξ ∂W.lawZ, HatCtx ξ 0 ∧
    ∀ k : ℕ, ∃ w : ℕ, yVtx (shiftSeq ξ 0) k = some w ∧ HatVtx ξ 0 w ∧
      ∃ m : ℕ, w = endId (shiftSeq ξ 0) m false := by
  filter_upwards [BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W, ae_hatCtx W, cmpCtx_zero_ae W]
    with ξ hO hctx hcmp
  have hL := hL_of_oscZ hO
  have hR := hR_of_oscZ hO
  refine ⟨hctx 0 0 (by
    have := tauK_pos hR 0
    rw [eta_zero] at this
    exact this), fun k => ?_⟩
  have h := yVtx_eq_bvtx hL hR k
  exact ⟨_, h, hatVtx_yVtx hcmp h, yVtx_tail hL k⟩

end BipolarBusemann.Internal.Section4

end
