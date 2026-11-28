module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45GlueFactor

/-!
# The `hdet` reduction to ball-level determination (packet RigidTk, part B)

* `BallEq R a b`: the radius-`R` classes of two optional local maps agree (vacuous if either is `none`).
* `localMap_ext_of_ballEq`: two defined local maps with all balls equal are equal.
* `BallDet W X left`: ball-level determination of the three glue clauses of Lemma 4.5 (the radius `R` of the
  pieces depends on the target radius `r` and on the past list).
* `hdet_of_ballDet`: `BallDet` plus almost sure definedness gives the `hdet` hypothesis of
  `lemma45_of_determined`, verbatim.
* `lemma45_of_ballDet`: **conditional helper** (not the statement `lemma45`), Lemma 4.5 from `BallDet`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory ProbabilityTheory Set

/-- the radius-`R` classes of two optional local maps agree (vacuous if either is `none`) -/
def BallEq (R : ℕ) (a b : Option LocalMap) : Prop :=
  ∀ c c' : LocalMap, a = some c → b = some c' → c.1 R = c'.1 R

theorem BallEq.of_eq {R : ℕ} {a b : Option LocalMap} (h : a = b) : BallEq R a b := by
  intro c c' ha hb
  rw [ha, hb] at h
  exact congrArg (fun x : LocalMap => x.1 R) (Option.some.inj h)

theorem BallEq.refl (R : ℕ) (a : Option LocalMap) : BallEq R a a := BallEq.of_eq rfl

theorem localMap_ext_of_ballEq {a b : Option LocalMap} (ha : a.isSome) (hb : b.isSome)
    (h : ∀ R, BallEq R a b) : a = b := by
  obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨c', rfl⟩ := Option.isSome_iff_exists.1 hb
  congr 1
  exact Subtype.ext (funext fun R => h R c c' rfl rfl)

/-- ball-level determination of the three glue clauses; `R` may depend on the radius and on the past list -/
def BallDet (W : Weights) (X : XDPKind) (left : Bool) : Prop :=
  ∃ S : Set (ℤ → Step), W.lawZ Sᶜ = 0 ∧
    (∀ (r : ℕ) (l : List Step), ∃ R : ℕ, ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ k k' : ℤ,
      (0 ≤ k → 0 ≤ k' → pastOf ξ k = l → pastOf ξ' k' = l →
        BallEq R (qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0)
          (qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0) →
        BallEq R (hatMap' (shiftSeq ξ (tauZ ξ k))) (hatMap' (shiftSeq ξ' (tauZ ξ' k'))) →
        BallEq r (qSideMap left X true (shiftSeq ξ 0) k) (qSideMap left X true (shiftSeq ξ' 0) k')) ∧
      (k ≤ 0 → k' ≤ 0 →
        BallEq R (hatMap' (shiftSeq ξ (tauZ ξ k))) (hatMap' (shiftSeq ξ' (tauZ ξ' k'))) →
        BallEq R (qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0)
          (qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0) →
        BallEq r (qSideMap left X true (shiftSeq ξ 0) k) (qSideMap left X true (shiftSeq ξ' 0) k')) ∧
      (k ≤ 0 → k' ≤ 0 → pastOf ξ k = l → pastOf ξ' k' = l →
        BallEq R (qSideMap left X false (Zhat (shiftSeq ξ (tauZ ξ k))) 0)
          (qSideMap left X false (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0) →
        BallEq r (qSideMap left X false (shiftSeq ξ 0) k) (qSideMap left X false (shiftSeq ξ' 0) k')))

/-- the reduction: ball determination plus a.s. definedness gives the `hdet` hypothesis of
`lemma45_of_determined`, verbatim (the hypothesis `hsome'` is not needed: equality of the pieces gives
`BallEq` at every radius whether or not they are defined) -/
theorem hdet_of_ballDet (W : Weights) (X : XDPKind) (left : Bool) (hB : BallDet W X left)
    (hsome : ∀ᵐ ξ ∂W.lawZ, ∀ (side : Bool) (k : ℤ), (qSideMap left X side (shiftSeq ξ 0) k).isSome)
    (_hsome' : ∀ᵐ ξ ∂W.lawZ, ∀ (side : Bool) (k : ℤ),
      (qSideMap left X side (Zhat (shiftSeq ξ (tauZ ξ k))) 0).isSome ∧ (hatMap' (shiftSeq ξ (tauZ ξ k))).isSome) :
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

/-- **Lemma 4.5, conditional on `BallDet`.**  (Conditional helper with a distinct name; it is the conclusion of
`lemma45_of_determined` with `hdet` supplied by `hdet_of_ballDet`.) -/
theorem lemma45_of_ballDet (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ)
    [StandardBorelSpace (Option LocalMap)]
    (hmeas : ∀ (side : Bool) (k : ℤ),
      AEMeasurable (fun ξ => qSideMap left xdp side (shiftSeq ξ 0) k) W.lawZ)
    (hB : BallDet W xdp left)
    (hsome : ∀ᵐ ξ ∂W.lawZ, ∀ (side : Bool) (k : ℤ), (qSideMap left xdp side (shiftSeq ξ 0) k).isSome)
    (hsome' : ∀ᵐ ξ ∂W.lawZ, ∀ (side : Bool) (k : ℤ),
      (qSideMap left xdp side (Zhat (shiftSeq ξ (tauZ ξ k))) 0).isSome ∧
        (hatMap' (shiftSeq ξ (tauZ ξ k))).isSome) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) W.lawZ W.lawZ) :=
  lemma45_of_determined W xdp left k hmeas (hdet_of_ballDet W xdp left hB hsome hsome')

end BipolarBusemann.Internal.Section4

end
