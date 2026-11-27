/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.Lemma219Key
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MLR
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMLR
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Maps.Weights_massMLR
public import BipolarBusemann.Frozen.Maps.Weights_lawMLR
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.leftPart_opt
public import BipolarBusemann.Frozen.Geodesic.rightPart_opt
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt

/-!
# Lemma 2.19, leftmost case (packet CG11, part 2)

`lemma219_leftmost`: the conditional independence of `M^L` and `M^R` given `|P|`, from the key lemma
`key_lemma` by `ProbabilityTheory.cond_apply`.  The a.s. conjunct holds everywhere (`parts_spec`).
The degenerate masses `0` and `⊤` need no separate treatment (`inv_mul_factor`), and `hC` is not used.
-/

@[expose] public section

noncomputable section

open scoped Classical ENNReal NNReal

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann

namespace CutGlue

theorem inv_mul_factor {u a p q : ℝ≥0∞} (hu : u * a = p * q) (ha : a ≤ u) (hp : p ≤ u)
    (hq : q ≤ u) : u⁻¹ * a = (u⁻¹ * p) * (u⁻¹ * q) := by
  rcases eq_or_ne u 0 with rfl | h0
  · have ha0 : a = 0 := le_antisymm ha zero_le
    have hp0 : p = 0 := le_antisymm hp zero_le
    simp [ha0, hp0]
  rcases eq_or_ne u ⊤ with rfl | hT
  · simp
  · symm
    calc (u⁻¹ * p) * (u⁻¹ * q) = u⁻¹ * u⁻¹ * (p * q) := by ring
      _ = u⁻¹ * u⁻¹ * (u * a) := by rw [hu]
      _ = u⁻¹ * (u⁻¹ * u) * a := by ring
      _ = u⁻¹ * a := by rw [ENNReal.inv_mul_cancel h0 hT, mul_one]

/-- **Lemma 2.19, leftmost case.** -/
theorem lemma219_leftmost (W : Weights) (xdp : XDPKind) (ℓ r : ℕ) :
    (∀ᵐ ω ∂(W.lawMLR ℓ r), (leftPart? xdp ω.2).isSome ∧ (rightPart? xdp ω.2).isSome ∧
      (geodLen? xdp ω.2).isSome) ∧
    ∀ (h : ℕ) (A B : Set (Option MAll)),
    ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
        ((fun ω : MLR ℓ r => leftPart? xdp ω.2) ⁻¹' A ∩ (fun ω : MLR ℓ r => rightPart? xdp ω.2) ⁻¹' B) =
      ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => leftPart? xdp ω.2) ⁻¹' A) *
        ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => rightPart? xdp ω.2) ⁻¹' B) := by
  refine ⟨Filter.Eventually.of_forall fun ω => ⟨leftPart?_isSome xdp ω.2, rightPart?_isSome xdp ω.2,
    geodLen?_isSome xdp ω.2⟩, ?_⟩
  intro h A B
  have hS : MeasurableSet ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h}) :=
    MeasurableSpace.measurableSet_top
  simp only [cond_apply hS]
  set S : Set (MLR ℓ r) := {m | geodLen? xdp m.2 = some h} with hSdef
  set A' : Set (MLR ℓ r) := {m | leftPart? xdp m.2 ∈ A} with hA'
  set B' : Set (MLR ℓ r) := {m | rightPart? xdp m.2 ∈ B} with hB'
  have e1 : (fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h} = S := rfl
  have e2 : (fun ω : MLR ℓ r => leftPart? xdp ω.2) ⁻¹' A = A' := rfl
  have e3 : (fun ω : MLR ℓ r => rightPart? xdp ω.2) ⁻¹' B = B' := rfl
  rw [e1, e2, e3, ← Set.inter_assoc, lawMLR_eq_wsum, lawMLR_eq_wsum, lawMLR_eq_wsum,
    lawMLR_eq_wsum]
  set z := (W.massMLR ℓ r)⁻¹
  have hkey := key_lemma W (X := xdp) (ℓ := ℓ) (r := r) (h := h) A B
  refine inv_mul_factor ?_ ?_ ?_ ?_
  · calc z * wsumMLR W S * (z * wsumMLR W (S ∩ A' ∩ B')) = z * z * (wsumMLR W S * wsumMLR W (S ∩ A' ∩ B')) := by
          ring
      _ = z * z * (wsumMLR W (S ∩ A') * wsumMLR W (S ∩ B')) := by rw [hkey]
      _ = _ := by ring
  · exact mul_le_mul_right (wsum_mono W (Set.inter_subset_left.trans Set.inter_subset_left)) _
  · exact mul_le_mul_right (wsum_mono W Set.inter_subset_left) _
  · exact mul_le_mul_right (wsum_mono W Set.inter_subset_left) _

end CutGlue

end BipolarBusemann

end
