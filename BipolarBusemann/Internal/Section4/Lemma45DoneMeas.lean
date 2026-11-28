module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdet
public import BipolarBusemann.Internal.Section4.Lemma45FinalCond
public import BipolarBusemann.Internal.Section4.SliceFactorBorel
public import BipolarBusemann.Internal.Section4.SliceMeasPath
public import BipolarBusemann.Internal.Section4.SliceFactorFinal
public import BipolarBusemann.Internal.Section4.LocFinOut

/-!
# Lemma 4.5, the standard hypotheses of `lemma45_of_determined`, discharged (packet G, assembly)

* `ae_qGeod_isSome_lawZ`: almost surely the q-most geodesic from every `x_k` exists.
* `qGeodMeasAE_lawZ`: `QGeodMeasAE W.lawZ X left k`.
* `aemeasurable_qSide_lawZ`: both sides of `P^q_{x_k}` are a.e. measurable.
* `hdet_of_ballDet_noPrime`: `hdet_of_ballDet` without the unused hypothesis `hsome'`.
* `lemma45_of_ballDet_only`: **conditional helper** (not the statement `lemma45`).  Lemma 4.5 from `BallDet`
  alone; every other hypothesis (standard Borel, a.e. measurability, definedness) is discharged.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory ProbabilityTheory Set

/-- Almost surely the q-most geodesic from every `x_k` exists. -/
theorem ae_qGeod_isSome_lawZ (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (qGeod left X (shiftSeq ξ 0) k).isSome := by
  filter_upwards [ae_qGeod_hat W X left, ae_tauK_isSome W] with ξ hg ht k
  obtain ⟨n, hn⟩ := ht k
  obtain ⟨q, -, -, hqk⟩ := hg k n hn
  simp [hqk]

theorem qGeodMeasAE_lawZ (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    QGeodMeasAE W.lawZ X left k :=
  qGeodMeasAE_of_locFinOut left k (ae_locFinOut W) ((ae_qGeod_isSome_lawZ W X left).mono fun ξ h => h k)

theorem aemeasurable_qSide_lawZ (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) (side : Bool) :
    AEMeasurable (fun ξ => qSideMap left X side (shiftSeq ξ 0) k) W.lawZ :=
  aemeasurable_qSideMap_shift (qGeodMeasAE_lawZ W X left k) side

/-- `hdet_of_ballDet` without the unused hypothesis `hsome'`. -/
theorem hdet_of_ballDet_noPrime (W : Weights) (X : XDPKind) (left : Bool) (hB : BallDet W X left)
    (hsome : ∀ᵐ ξ ∂W.lawZ, ∀ (side : Bool) (k : ℤ), (qSideMap left X side (shiftSeq ξ 0) k).isSome) :
    ∃ S : Set (ℤ → Step), W.lawZ Sᶜ = 0 ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ k k' : ℤ,
        (0 ≤ k → 0 ≤ k' → pastOf ξ k = pastOf ξ' k' →
          qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left X true (shiftSeq ξ 0) k = qSideMap left X true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left X true (shiftSeq ξ 0) k = qSideMap left X true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 → pastOf ξ k = pastOf ξ' k' →
          qSideMap left X false (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X false (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left X false (shiftSeq ξ 0) k = qSideMap left X false (shiftSeq ξ' 0) k') := by
  obtain ⟨S, hS0, hS⟩ := hB
  refine ⟨S ∩ {ξ | ∀ (side : Bool) (k : ℤ), (qSideMap left X side (shiftSeq ξ 0) k).isSome}, ?_, ?_⟩
  · have h1 : W.lawZ {ξ | ¬ ∀ (side : Bool) (k : ℤ), (qSideMap left X side (shiftSeq ξ 0) k).isSome} = 0 :=
      ae_iff.1 hsome
    rw [Set.compl_inter]
    refine measure_union_null hS0 ?_
    simpa [Set.compl_setOf] using h1
  · rintro ξ ⟨hξS, hξ⟩ ξ' ⟨hξ'S, hξ'⟩ k k'
    refine ⟨fun hk hk' hp ha hc => ?_, fun hk hk' hc ha => ?_, fun hk hk' hp ha => ?_⟩
    · refine localMap_ext_of_ballEq (hξ true k) (hξ' true k') fun r => ?_
      obtain ⟨R, hR⟩ := hS r (pastOf ξ k)
      exact (hR ξ hξS ξ' hξ'S k k').1 hk hk' rfl hp.symm (BallEq.of_eq ha) (BallEq.of_eq hc)
    · refine localMap_ext_of_ballEq (hξ true k) (hξ' true k') fun r => ?_
      obtain ⟨R, hR⟩ := hS r (pastOf ξ k)
      exact (hR ξ hξS ξ' hξ'S k k').2.1 hk hk' (BallEq.of_eq hc) (BallEq.of_eq ha)
    · refine localMap_ext_of_ballEq (hξ false k) (hξ' false k') fun r => ?_
      obtain ⟨R, hR⟩ := hS r (pastOf ξ k)
      exact (hR ξ hξS ξ' hξ'S k k').2.2 hk hk' rfl hp.symm (BallEq.of_eq ha)

/-- **Lemma 4.5, conditional on `BallDet` only.**  (Conditional helper with a distinct name; the three
standard hypotheses of `lemma45_of_ballDet` are discharged.) -/
theorem lemma45_of_ballDet_only (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ)
    (hB : BallDet W xdp left) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) W.lawZ W.lawZ) :=
  lemma45_of_determined W xdp left k (fun side k => aemeasurable_qSide_lawZ W xdp left k side)
    (hdet_of_ballDet_noPrime W xdp left hB
      ((ae_qSide_isSome W xdp left).mono fun ξ h side k => h k side))

end BipolarBusemann.Internal.Section4

end
