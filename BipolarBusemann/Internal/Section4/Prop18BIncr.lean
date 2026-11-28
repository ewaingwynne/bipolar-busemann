module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18BEdge
public import BipolarBusemann.Frozen.Busemann.BusemannAlong

/-!
# `prop_1_8_iii`: the bounds on the increments along `y_k` (packet B12b)

Almost surely, every function `Y` with the Busemann property along `{y_k}` (`BusemannAlong`, `K = Ici 0`) has
`Y(k) - Y(k-1) ≤ -1` (LDP) resp. `≥ -1` (SDP) for `k ≥ 1`: the right boundary is an admissible sequence
(`ae_east_admissible_tails`, `y_k` is a tail of an active edge) and `y_{k-1} → y_k` is an edge of `β_0`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver MeasureTheory BipolarBusemann.Internal.Quadrant

theorem ae_prop18_iii (W : Weights) (xdp : XDPKind) : ∀ᵐ ξ ∂W.lawZ, ∀ Y : ℕ → ℤ,
    BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y k.1.toNat) →
    ∀ k : ℕ+,
      (xdp = XDPKind.ldp → Y k - Y ((k : ℕ) - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ Y k - Y ((k : ℕ) - 1)) := by
  filter_upwards [ae_east_admissible_tails W, BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W]
    with ξ hadm hO Y hY k
  have hL := hL_of_oscZ hO
  have hR := hR_of_oscZ hO
  obtain ⟨u, hu, hU⟩ := hY
  have hu' : ∀ k : ℤ, k ∈ Set.Ici (0 : ℤ) → yVtx (shiftSeq ξ 0) k.toNat = some (hpNat (u k)) :=
    fun k hk => hu k hk
  have hA := hadm (Set.Ici 0) u fun k hk => by
    obtain ⟨m, hm⟩ := yVtx_tail hL k.toNat
    refine ⟨m, ?_⟩
    have := (hu' k hk).symm.trans (by rw [yVtx_eq_bvtx hL hR])
    exact (Option.some.inj this).trans hm
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
  obtain ⟨e⟩ := p18b_hom hL hR (a := u (j : ℤ)) (b := u ((j + 1 : ℕ) : ℤ)) (j := j)
    (by simpa using hu' (j : ℤ) (Set.mem_Ici.2 (by positivity)))
    (by simpa using hu' ((j + 1 : ℕ) : ℤ) (Set.mem_Ici.2 (by positivity)))
  have hj0 : (j : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.2 (by positivity)
  have hj1 : ((j + 1 : ℕ) : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.2 (by positivity)
  obtain ⟨w, ⟨m, n, hm, hn, hmn⟩⟩ := ((hU.2 _ hA ⟨(j : ℤ), hj0⟩ ⟨((j + 1 : ℕ) : ℤ), hj1⟩).exists)
  have hm' := (qb_fin_eq_some_iff (ζ := shiftSeq ξ 0) xdp).1 hm
  have hn' := (qb_fin_eq_some_iff (ζ := shiftSeq ξ 0) xdp).1 hn
  obtain ⟨h1, h2⟩ := t17_dist_edge (V := HalfPlane (shiftSeq ξ 0)) xdp e hm' hn'
  have hk : ((k : ℕ) : ℕ) - 1 = j := by omega
  rw [hk, hj]
  change Y (j + 1) - Y j = _ at hmn
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h1 h
    omega
  · have := h2 h
    omega

end BipolarBusemann.Internal.Section4

end
