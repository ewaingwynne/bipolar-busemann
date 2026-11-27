/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadLaw
public import BipolarBusemann.Internal.Quadrant.BeadWeight
public import BipolarBusemann.Frozen.Infinite.firstBead
public import BipolarBusemann.Frozen.Maps.MAll

/-!
# Lemma 3.14, assembly from the bead criterion (packet G8)

`BeadCriterion` is the geometric statement of packet G7 (`{firstBead = d}` is, almost surely, the
cylinder of the walk of `d` followed by an east step, intersected with `B_n`).
`lemma_3_14_of_beadCriterion` derives the frozen conclusion of `lemma_3_14` from it (the probability
identity of `BeadLaw` and the face weights of `BeadWeight`).  This is a conditional helper: it is NOT the
anchor; the hypothesis is discharged by G7.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Cor26

/-- The bead criterion (G7) for the class of `M`: for every cone walk `w` whose KMSW image is the class of `M`,
almost surely `firstBead ζ` is that class iff `ζ` starts with `w` followed by an east step and `B_n` holds. -/
def BeadCriterion (μ : Measure (ℕ → Step)) {n ℓ r : ℕ} (M : Rep n ℓ r) : Prop :=
  ∀ w : List Step, IsConeWalk n ℓ r w → KReps (runSteps w) (Quotient.mk (isoSetoid n ℓ r) M) →
    ∀ᵐ ζ ∂μ, (firstBead ζ = some (⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M⟩ : MAll) ↔
      (ζ ∈ {ζ : ℕ → Step | ∀ i (h : i < (w ++ [Step.east]).length), ζ i = (w ++ [Step.east])[i]} ∧
        ζ ∈ quadB n))

theorem partSum_nonneg_cone_append {n ℓ r : ℕ} {w : List Step} (h : IsConeWalk n ℓ r w) :
    ∀ j ≤ (w ++ [Step.east]).length, 0 ≤ (partSum (w ++ [Step.east]) j).1 := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j (w.length + 1) with hlt | hge
  · rw [partSum_append_le w _ (by omega)]
    exact (h.2.2 j (by omega)).1
  · have : j = w.length + 1 := by omega
    subst this
    rw [partSum_append_singleton, Prod.fst_add, h.2.1]
    have : Step.east.vec.1 = 1 := rfl
    omega

theorem lemma_3_14_of_beadCriterion (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    {n ℓ r : ℕ} (M : Rep n ℓ r) (hcrit : BeadCriterion μ M) :
    μ {ζ | firstBead ζ = some (⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M⟩ : MAll)} =
      W.nu {Step.east} ^ (n - ∑ᶠ p : ℕ+ × ℕ+, faceCount M.1 M.2.1.noMissing p.1 p.2) *
        ∏ᶠ p : ℕ+ × ℕ+, W.nu {Step.face ((p.2 : ℕ) - 1) ((p.1 : ℕ) - 1)} ^
          faceCount M.1 M.2.1.noMissing p.1 p.2 := by
  obtain ⟨w, hwn, hK, hprod⟩ := exists_cone_walk_weight W M
  have hae := hcrit w.1 w.2 hK
  rw [← hprod]
  have hlen : (w.1 ++ [Step.east]).length = n := by simp [hwn]
  have hset : {ζ : ℕ → Step | firstBead ζ = some (⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M⟩ : MAll)} =ᵐ[μ]
      ({ζ : ℕ → Step | ∀ i (h : i < (w.1 ++ [Step.east]).length), ζ i = (w.1 ++ [Step.east])[i]} ∩
        quadB n : Set (ℕ → Step)) := by
    filter_upwards [hae] with ζ hζ
    exact propext hζ
  rw [measure_congr hset]
  exact quadrantLaw_cyl_inter_quadB' W hμ _ (partSum_nonneg_cone_append w.2) hlen

end BipolarBusemann.Internal.Quadrant

end
