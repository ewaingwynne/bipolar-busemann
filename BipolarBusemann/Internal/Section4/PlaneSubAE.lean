module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneSubMain
public import BipolarBusemann.Internal.Section4.Lemma42Edge
public import BipolarBusemann.Internal.Section4.BetaMain

/-!
# Plane sub-maps: almost sure existence for `M̂_{n,∞}` and `M̂'_{n,∞}` (packet BH2)

In plane terms (`ξ : ℤ → Step`, edge sets of times): almost surely, for every `n`, the sub-map classes of the
edge sets `hatEdges ξ n` (no flags, rooted at `λ_n`) and `hatEdges' ξ n` (flags `hatMissing' ξ n`, rooted at
`β_n(1)`) exist.  These are the plane forms of Prop 4.1 (c) and (b); they do not need the half-plane stages.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.LocalLimit.Exhaust

/-- Plane form of Prop 4.1 (c): the class of `M̂_{n,∞}`, rooted at `λ_n`, exists. -/
theorem planeSubBall_hatEdges_exists (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, ∃ x : LocalMap, planeSubBall ξ (hatEdges ξ n) ∅ n = some x := by
  filter_upwards [ae_vertexExh W, lemma42_ae W] with ξ hV h n
  exact planeSubBall_exists hV _ _ (((h n).2.2 n).2 ⟨le_rfl, Relation.ReflTransGen.refl⟩)

/-- Plane form of Prop 4.1 (b): the class of `M̂'_{n,∞}` (flags `hatMissing' ξ n`), rooted at `β_n(1)`,
exists. -/
theorem planeSubBall_hatEdges'_exists (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, ∃ x : LocalMap,
      planeSubBall ξ (hatEdges' ξ n) (hatMissing' ξ n) ((betaV ξ n 1).getD n) = some x := by
  filter_upwards [ae_vertexExh W, section412 W] with ξ hV h n
  obtain ⟨t, ht, -⟩ := (h n).1 1
  rw [ht, Option.getD_some]
  exact planeSubBall_exists hV _ _ (Or.inr (Or.inl ⟨1, ht⟩))

end BipolarBusemann.Internal.Section4

end
