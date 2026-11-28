module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop41LawBall
public import BipolarBusemann.Internal.Section4.Prop41LawMain
public import BipolarBusemann.Internal.Section4.Lemma413Beta
public import BipolarBusemann.Internal.Quadrant.InfGeodLink
public import BipolarBusemann.Internal.Quadrant.Forward
public import BipolarBusemann.Frozen.Quadrant.hatMap_prime

/-!
# Prop 4.1 (packet B5a), conjunct (b): `hatMap'` is almost surely defined

If `L` and `R` are unbounded below, the first edge `β_0(1)` of the frozen leftmost path exists
(`leftPathHalf_bedge`), and the radius-`r` balls of the restricted maps `M̂'` stabilise since every vertex is
eventually frozen (`p41_ballOfSub_exists`).  `prop41_b` transfers this to every `shiftSeq ξ n`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory

theorem hatMap'_exists_of_unbounded {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) : ∃ x : LocalMap, hatMap' ζ = some x := by
  have h := leftPathHalf_bedge hL hR 0
  have h' : leftOutHalf ζ (endId ζ 0 false) = some (bedge ζ 0) := h
  have hend : edgeEnd ζ (bedge ζ 0) false = some 0 := by
    have := (leftOutHalf_spec ζ h').2
    rwa [endId_zero_false] at this
  have hD : bedge ζ 0 ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) true := Or.inl ⟨0, h⟩
  obtain ⟨x, hx⟩ := p41_ballOfSub_exists (ζ := ζ) hL hR _ (betaEdgesHalf ζ) hD hend
  exact ⟨x, by unfold hatMap'; rw [h']; exact hx⟩

/-- `hatMap'` is `W.lawN`-almost surely defined. -/
theorem ae_lawN_hatMap'_isSome (W : Weights) : ∀ᵐ ζ ∂W.lawN, (hatMap' ζ).isSome := by
  filter_upwards [zl_ae_goodSeq W] with ζ hG
  obtain ⟨x, hx⟩ := hatMap'_exists_of_unbounded hG.1 hG.2
  rw [hx]; rfl

/-- **Prop 4.1 (b)**, for every `n : ℤ`. -/
theorem prop41_b (W : Weights) (n : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, (hatMap' (shiftSeq ξ n)).isSome :=
  ae_shiftSeq_of_lawN W (ae_lawN_hatMap'_isSome W) n

end BipolarBusemann.Internal.Section4

end
