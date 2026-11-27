/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.Lemma219Leftmost
public import BipolarBusemann.Internal.CutGlue.Lemma219MirrorParts
public import BipolarBusemann.Internal.Mirror.Weighted
public import BipolarBusemann.Frozen.Walk.Weights_dual
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MLR
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMLR
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Maps.Weights_massMLR
public import BipolarBusemann.Frozen.Maps.Weights_lawMLR
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.leftPartOfRightmost_opt
public import BipolarBusemann.Frozen.Geodesic.rightPartOfRightmost_opt
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt

/-!
# Lemma 2.19, rightmost case (packet CG12, part 4)

`lemma219_rightmost` follows from `lemma219_leftmost` for `W.dual` and the mirror bijection
`mirrorMLR : MLR ℓ r ≃ MLR r ℓ`: by `leftPartOfRightmost?_mirrorClass`, `rightPartOfRightmost?_mirrorClass`
and `geodLen?_mirrorClass` the three functions of the statement are the leftmost ones for the mirror
(composed with `mirrorAll` and a swap of the two sets), and by `lawMLR_dual` the law of the mirror is the
pushforward of the law; `cond_preimage_equiv` transports conditional measures along a measurable
equivalence.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann

namespace CutGlue

theorem cond_preimage_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (σ : α ≃ β) (hσ : Measurable σ) {S T : Set β} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    cond μ (σ ⁻¹' S) (σ ⁻¹' T) = cond (μ.map σ) S T := by
  rw [cond_apply (hσ hS), cond_apply hS, Measure.map_apply hσ hS, ← Set.preimage_inter,
    Measure.map_apply hσ (hS.inter hT)]

/-- The mirror bijection on `MLR` acts on the second component by `mirrorClass`. -/
theorem mirrorMLR_snd {ℓ r : ℕ} (ω : MLR ℓ r) : (Mirror.mirrorMLR ℓ r ω).2 = Mirror.mirrorClass ω.2 :=
  rfl

theorem mirrorMLR_fst {ℓ r : ℕ} (ω : MLR ℓ r) : (Mirror.mirrorMLR ℓ r ω).1 = ω.1 := rfl

theorem leftPartOfRightmost?_eq_mirror (X : XDPKind) {ℓ r : ℕ} (ω : MLR ℓ r) :
    leftPartOfRightmost? X ω.2 = (rightPart? X (Mirror.mirrorMLR ℓ r ω).2).map mirrorAll := by
  have h := leftPartOfRightmost?_mirrorClass X (Mirror.mirrorClass ω.2)
  rw [Mirror.mirrorClass_mirrorClass] at h
  exact h

theorem rightPartOfRightmost?_eq_mirror (X : XDPKind) {ℓ r : ℕ} (ω : MLR ℓ r) :
    rightPartOfRightmost? X ω.2 = (leftPart? X (Mirror.mirrorMLR ℓ r ω).2).map mirrorAll := by
  have h := rightPartOfRightmost?_mirrorClass X (Mirror.mirrorClass ω.2)
  rw [Mirror.mirrorClass_mirrorClass] at h
  exact h

theorem geodLen?_eq_mirror (X : XDPKind) {ℓ r : ℕ} (ω : MLR ℓ r) :
    geodLen? X ω.2 = geodLen? X (Mirror.mirrorMLR ℓ r ω).2 := by
  have h := geodLen?_mirrorClass X (Mirror.mirrorClass ω.2)
  rw [Mirror.mirrorClass_mirrorClass] at h
  exact h

/-- **Lemma 2.19, rightmost case.** -/
theorem lemma219_rightmost (W : Weights) (xdp : XDPKind) (ℓ r : ℕ) :
    (∀ᵐ ω ∂(W.lawMLR ℓ r), (leftPartOfRightmost? xdp ω.2).isSome ∧
      (rightPartOfRightmost? xdp ω.2).isSome ∧ (geodLen? xdp ω.2).isSome) ∧
    ∀ (h : ℕ) (A B : Set (Option MAll)),
    ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
        ((fun ω : MLR ℓ r => leftPartOfRightmost? xdp ω.2) ⁻¹' A ∩
          (fun ω : MLR ℓ r => rightPartOfRightmost? xdp ω.2) ⁻¹' B) =
      ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => leftPartOfRightmost? xdp ω.2) ⁻¹' A) *
        ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => rightPartOfRightmost? xdp ω.2) ⁻¹' B) := by
  refine ⟨Filter.Eventually.of_forall fun ω => ?_, ?_⟩
  · rw [leftPartOfRightmost?_eq_mirror, rightPartOfRightmost?_eq_mirror, geodLen?_eq_mirror]
    simp only [Option.isSome_map]
    exact ⟨rightPart?_isSome xdp _, leftPart?_isSome xdp _, geodLen?_isSome xdp _⟩
  intro h A B
  obtain ⟨-, hind⟩ := lemma219_leftmost W.dual xdp r ℓ
  set σ := Mirror.mirrorMLR ℓ r with hσ
  have hmeas : Measurable σ := fun _ _ => MeasurableSpace.measurableSet_top
  have hS : ∀ s : Set (MLR r ℓ), MeasurableSet s := fun _ => MeasurableSpace.measurableSet_top
  set A₂ : Set (Option MAll) := Option.map mirrorAll ⁻¹' A with hA₂
  set B₂ : Set (Option MAll) := Option.map mirrorAll ⁻¹' B with hB₂
  have eS : (fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h} =
      σ ⁻¹' ((fun ω : MLR r ℓ => geodLen? xdp ω.2) ⁻¹' {some h}) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, geodLen?_eq_mirror xdp ω]; exact Iff.rfl
  have eA : (fun ω : MLR ℓ r => leftPartOfRightmost? xdp ω.2) ⁻¹' A =
      σ ⁻¹' ((fun ω : MLR r ℓ => rightPart? xdp ω.2) ⁻¹' A₂) := by
    ext ω; simp only [Set.mem_preimage, hA₂, leftPartOfRightmost?_eq_mirror xdp ω]; exact Iff.rfl
  have eB : (fun ω : MLR ℓ r => rightPartOfRightmost? xdp ω.2) ⁻¹' B =
      σ ⁻¹' ((fun ω : MLR r ℓ => leftPart? xdp ω.2) ⁻¹' B₂) := by
    ext ω; simp only [Set.mem_preimage, hB₂, rightPartOfRightmost?_eq_mirror xdp ω]; exact Iff.rfl
  have hν : W.dual.lawMLR r ℓ = (W.lawMLR ℓ r).map σ := Mirror.lawMLR_dual W ℓ r
  rw [eS, eA, eB, ← Set.preimage_inter, cond_preimage_equiv _ σ hmeas (hS _) (hS _),
    cond_preimage_equiv _ σ hmeas (hS _) (hS _), cond_preimage_equiv _ σ hmeas (hS _) (hS _),
    ← hν, Set.inter_comm, hind h B₂ A₂, mul_comm]

end CutGlue

end BipolarBusemann

end
