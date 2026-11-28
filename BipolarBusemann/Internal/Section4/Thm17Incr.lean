module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17Edge
public import BipolarBusemann.Frozen.Busemann.BusemannAlong

/-!
# `thm_1_7_iii`: the bounds on the increments (packet III, S17.0 and S17.4)

Almost surely, for every function `U` with the Busemann property along `{x_k}` (`BusemannAlong`), the increment
`U(k) - U(k-1)`, `k ≥ 1`, is the eventual difference `XDP(x_k, w_j) - XDP(x_{k-1}, w_j)` along the admissible sequence
`w = eastVtx` (`ae_east_admissible`), and the edge `x_{k-1} → x_k` (`t17_hom`) gives `≤ -1` in the LDP case and `≥ -1` in
the SDP case.  No uniqueness argument and no `busLim` are needed.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant Filter

/-- **S17.4 (a.s. form).**  For every integer function `Y` of the Busemann type along `{x_k}`, the increments for
`k ≥ 1` are `≤ -1` (LDP) resp. `≥ -1` (SDP). -/
theorem ae_thm17_iii (W : Weights) (xdp : XDPKind) : ∀ᵐ ξ ∂W.lawZ, ∀ Y : ℤ → ℤ,
    BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => Y k.1) →
    ∀ k : ℤ, 1 ≤ k →
      (xdp = XDPKind.ldp → Y k - Y (k - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ Y k - Y (k - 1)) := by
  filter_upwards [ae_east_admissible W, BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ hadm hO Y hY k hk
  obtain ⟨u, hu, -, hU⟩ := hY
  have hu' : ∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k)) := fun k => hu k (Set.mem_univ k)
  have hR := hR_of_oscZ hO
  have hA := hadm u hu'
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = ((j + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
  obtain ⟨e⟩ := t17_hom hR hu' j
  obtain ⟨w, ⟨m, n, hm, hn, hmn⟩⟩ :=
    ((hU _ hA ⟨(j : ℤ), Set.mem_univ _⟩ ⟨((j + 1 : ℕ) : ℤ), Set.mem_univ _⟩).exists)
  have hm' := (qb_fin_eq_some_iff (ζ := shiftSeq ξ 0) xdp).1 hm
  have hn' := (qb_fin_eq_some_iff (ζ := shiftSeq ξ 0) xdp).1 hn
  obtain ⟨h1, h2⟩ := t17_dist_edge (V := HalfPlane (shiftSeq ξ 0)) xdp e hm' hn'
  have hk : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
  rw [hk]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h1 h
    change Y ((j + 1 : ℕ) : ℤ) - Y (j : ℤ) = _ at hmn
    omega
  · have := h2 h
    change Y ((j + 1 : ℕ) : ℤ) - Y (j : ℤ) = _ at hmn
    omega

end BipolarBusemann.Internal.Section4

end
