module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SeedMain
public import BipolarBusemann.Internal.Section4.Lemma45Some
public import BipolarBusemann.Internal.Section4.Lemma45Main

/-!
# Lemma 4.5, assembly from the glue functions alone (packet B9A-REST)

* `lemma45_of_qSide_functions`: **conditional helper** (not the statement `lemma45`).  The conclusion of
  Lemma 4.5 from the glue functions `Γ₁, Γ₂, Γ₃` of `qSide_functions` alone; the other two hypotheses of
  `lemma45_of_glue` are discharged by `ae_qSide_right_eq_hat` and `ae_qSide_isSome`.
* `ae_qSide_isSome_both`, `identDistrib_qSide_right`: the parts of Lemma 4.5 that do not use the glue functions:
  both sides are almost surely defined, and for `k ≥ 0` the right side has the law of the right side at `k = 0`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory ProbabilityTheory

/-- Both sides of `P^q_{x_k}` in `M_{0,∞}` are almost surely defined (first clause of `lemma45`). -/
theorem ae_qSide_isSome_both (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left xdp false (shiftSeq ξ 0) k).isSome := by
  filter_upwards [ae_qSide_isSome W xdp left] with ξ h
  exact ⟨h k true, h k false⟩

/-- **Lemma 4.5, conditional on the glue functions only.** -/
theorem lemma45_of_qSide_functions (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ)
    (h4 : ∃ (Γ₁ : List Step → Option LocalMap → Option LocalMap → Option LocalMap)
      (Γ₂ : Option LocalMap → Option LocalMap → Option LocalMap)
      (Γ₃ : List Step → Option LocalMap → Option LocalMap),
      (∀ l, Measurable fun a : Option LocalMap × Option LocalMap => Γ₁ l a.1 a.2) ∧
      Measurable (fun a : Option LocalMap × Option LocalMap => Γ₂ a.1 a.2) ∧ (∀ l, Measurable (Γ₃ l)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
        (0 ≤ k → qSideMap left xdp true (shiftSeq ξ 0) k =
          Γ₁ (pastOf ξ k) (qSideMap left xdp true (Zhat (shiftSeq ξ (n : ℤ))) 0)
            (hatMap' (shiftSeq ξ (n : ℤ)))) ∧
        (k ≤ 0 → qSideMap left xdp true (shiftSeq ξ 0) k =
          Γ₂ (hatMap' (shiftSeq ξ (n : ℤ))) (qSideMap left xdp true (Zhat (shiftSeq ξ (n : ℤ))) 0)) ∧
        (k ≤ 0 → qSideMap left xdp false (shiftSeq ξ 0) k =
          Γ₃ (pastOf ξ k) (qSideMap left xdp false (Zhat (shiftSeq ξ (n : ℤ))) 0))) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) W.lawZ W.lawZ) :=
  lemma45_of_glue W xdp left k (ae_qSide_right_eq_hat W xdp left) h4 (ae_qSide_isSome_both W xdp left k)

/-- For `k ≥ 0` the right side of `P^q_{x_k}` is almost surely the measurable quadrant side `skelA`. -/
theorem ae_qSide_right_eq_skelA (W : Weights) (xdp : XDPKind) (left : Bool) {k : ℤ} (hk : 0 ≤ k) :
    (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) =ᵐ[W.lawZ] skelA W xdp left false k := by
  filter_upwards [ae_qSide_right_eq_hat W xdp left, ae_exists_tau W k,
    ae_qSide_eq_skelA W xdp left false k] with ξ h1 ⟨n, hn, htz⟩ h2
  have hn' : tauK (shiftSeq ξ 0) ((k.toNat : ℕ) : ℤ) = some n := by
    rw [Int.toNat_of_nonneg hk]; exact hn
  have := h1 k.toNat n hn'
  rw [Int.toNat_of_nonneg hk] at this
  show qSideMap left xdp false (shiftSeq ξ 0) k = skelA W xdp left false k ξ
  rw [this, ← htz]; exact h2

/-- **Third clause of `lemma45`, unconditionally**: for `k ≥ 0` the right side at `x_k` has the law of the
right side at `x_0`. -/
theorem identDistrib_qSide_right (W : Weights) (xdp : XDPKind) (left : Bool) {k : ℤ} (hk : 0 ≤ k) :
    IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ := by
  have hmeas : ∀ j : ℤ, Measurable (skelA W xdp left false j) := measurable_skelA W xdp left false
  have h1 := ae_qSide_right_eq_skelA W xdp left hk
  have h0 := ae_qSide_right_eq_skelA W xdp left (le_refl (0 : ℤ))
  refine ⟨((hmeas k).aemeasurable).congr h1.symm, ((hmeas 0).aemeasurable).congr h0.symm, ?_⟩
  rw [Measure.map_congr h1, Measure.map_congr h0, map_skelA, map_skelA]

end BipolarBusemann.Internal.Section4

end
