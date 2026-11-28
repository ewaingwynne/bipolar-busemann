module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45BallFrozen
public import BipolarBusemann.Internal.Section4.Lemma45SideGeod
public import BipolarBusemann.Internal.Section4.CoalHelp
public import BipolarBusemann.Internal.Section4.ContainTau

/-!
# Lemma 4.5, both sides of the q-most geodesic of `M_{0,∞}` are defined (packet B9A-REST, `hsome`)

`ae_qSide_isSome`: almost surely, for every `k ∈ ℤ` and both sides, `qSideMap left X side (shiftSeq ξ 0) k` is
`some _`.  The geodesic exists by `ae_qGeod_hat` (the transfer of the quadrant geodesic), and the ball limit of
the restriction of `M_{0,∞}` to any edge set rooted at an edge of the set exists by `ballOfSub_spec_of_root`
(every vertex is eventually frozen).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The side of a q-most geodesic of a half-plane walk with `L`, `R` unbounded below is defined. -/
theorem qSideMap_isSome_of_qGeod {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (X : XDPKind) (left side : Bool) (k : ℤ) {p : ℕ → ℕ}
    (hp : qGeod left X ζ k = some p) : (qSideMap left X side ζ k).isSome := by
  obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.mp hp
  have hq := (qGeodFrom_spec hx).1
  have h0 : edgeEnd ζ (p 0) false = some x := hq.1.1
  have hD : p 0 ∈ SideEdgesHalf ζ (Set.range p) side := Or.inl ⟨0, rfl⟩
  obtain ⟨y, hy, -⟩ := ballOfSub_spec_of_root hL hR (SideEdgesHalf ζ (Set.range p) side) ∅ hD h0
  unfold qSideMap
  rw [hp]
  simp only [Option.bind_some]
  rw [hy]
  rfl

/-- **Definedness of the sides (`hsome` of `lemma45_of_glue`).** -/
theorem ae_qSide_isSome (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (side : Bool), (qSideMap left X side (shiftSeq ξ 0) k).isSome := by
  filter_upwards [ae_qGeod_hat W X left, ae_tauK_isSome W, ae_oscZ W] with ξ hg ht hO k side
  obtain ⟨n, hn⟩ := ht k
  obtain ⟨q, -, -, hqk⟩ := hg k n hn
  exact qSideMap_isSome_of_qGeod (hL_of_oscZ hO) (hR_of_oscZ hO) X left side k hqk

end BipolarBusemann.Internal.Section4

end
