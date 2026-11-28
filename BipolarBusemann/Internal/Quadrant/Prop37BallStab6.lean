/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab5
public import BipolarBusemann.Internal.Quadrant.Prop37GeodRestrict
public import BipolarBusemann.Frozen.Anchors.lemma_3_6
public import BipolarBusemann.Frozen.Quadrant.qSideMap
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Internal.Quadrant.BeadAssemble

/-!
# Prop 3.7 (a): both infinite sides are defined (packet G6b; `hsome`)

`ae_qSideMap_isSome`: almost surely both `qSideMap left xdp side ζ 0` are `some _`.  The geodesic
exists by the sealed Lemma 3.6, and the ball limit exists by `ballOfSub_spec` (local finiteness of the
quadrant map from its cut vertices).
-/

@[expose] public section

noncomputable section

open scoped Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

variable {ζ : ℕ → Step}

theorem qGeod_eq_some_of_exists_unique (X : XDPKind) (left : Bool) {p : ℕ → ℕ}
    (hex : ∃! p, IsQMostGeodesic left X ζ 0 p) (hp : IsQMostGeodesic left X ζ 0 p) :
    qGeod left X ζ 0 = some p := by
  have hex' : ∃! p, IsQMostGeodesic left X ζ (endId ζ 0 false) p := by
    rw [endId_zero_false]; exact hex
  unfold qGeod
  rw [xk_zero_p37]
  simp only [Option.bind_some]
  unfold qGeodFrom
  rw [dif_pos hex']
  congr 1
  exact (hex'.choose_spec.2 p (by rw [endId_zero_false]; exact hp)).symm

theorem qSideMap_isSome_of_geod (hg : BeadGood ζ) (X : XDPKind) (left side : Bool) {p : ℕ → ℕ}
    (hp : IsQMostGeodesic left X ζ 0 p) (hq : qGeod left X ζ 0 = some p) :
    ∃ x : LocalMap, qSideMap left X side ζ 0 = some x := by
  have h0 : edgeEnd ζ (p 0) false = some 0 := hp.1.1
  have hD : p 0 ∈ SideEdgesHalf ζ (Set.range p) side := Or.inl ⟨0, rfl⟩
  obtain ⟨x, hx, -⟩ := ballOfSub_spec hg _ hD h0
  exact ⟨x, by unfold qSideMap; rw [hq]; exact hx⟩

theorem ae_qSideMap_isSome (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ζ ∂μ, (qSideMap left xdp true ζ 0).isSome ∧ (qSideMap left xdp false ζ 0).isSome := by
  filter_upwards [ae_beadGood W hμ, lemma_3_6 W μ hμ xdp left] with ζ hg hl
  obtain ⟨p, hp, -⟩ := hl (hpOf ζ 0)
  have hq := qGeod_eq_some_of_exists_unique xdp left (hl (hpOf ζ 0)) hp
  obtain ⟨x1, h1⟩ := qSideMap_isSome_of_geod hg xdp left true hp hq
  obtain ⟨x2, h2⟩ := qSideMap_isSome_of_geod hg xdp left false hp hq
  rw [h1, h2]; exact ⟨rfl, rfl⟩

end BipolarBusemann.Internal.Quadrant

end
