/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadCond
public import BipolarBusemann.Internal.Quadrant.BeadCone
public import BipolarBusemann.Internal.Quadrant.StructureWalk
public import BipolarBusemann.Internal.Quadrant.Assembly
public import BipolarBusemann.Internal.KMSW.Thm25Main
public import BipolarBusemann.Internal.KMSW.Cor26Cyl
public import BipolarBusemann.Frozen.Geodesic.IsBead

/-!
# Lemma 3.14, the bead criterion from two geometric links (packets G7, G8)

The two geometric inputs of packet G7 are isolated as the propositions `BeadStageLink` (the frozen
`firstBead` is the class of the stage map `m_{0,T-1}`, `T` the first `A_n ∩ B_n` time) and
`BeadNoEarlierCut` (a bead has no earlier cut time).  From them, `beadCriterion_of_links` derives
`BeadCriterion` (a.s. `{firstBead = d}` = cylinder of the walk of `d` followed by an east step, intersected
with `B_n`), using Theorem 2.5 (injectivity of cone walks) and the walk-level facts of `BeadCone`.
These are conditional helpers: the two propositions are statements about the real objects (they are
exactly the geometry of `paper.txt:L1915-1931`), to be discharged by G7.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Cor26

/-- Walk-level good sample paths: `L̂ ≥ 0` and infinitely many times of `A_n ∩ B_n`. -/
def BeadGood (ζ : ℕ → Step) : Prop :=
  (∀ j, 0 ≤ (ZwalkN ζ j).1) ∧ {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite

theorem ae_beadGood (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, BeadGood ζ := by
  filter_upwards [ae_L_nonneg W hμ, ae_infinite_AB W hμ] with ζ h1 h2 using ⟨h1, h2⟩

/-- G7 (S314.1-S314.3), geometric link: if `m + 1` is the first `A_n ∩ B_n` time then the frozen `firstBead`
is the class of the stage map `m_{0,m}` (which lies in `M_{m+1, L̂(m)+1, 1-R̂(m)}`). -/
def BeadStageLink : Prop :=
  ∀ ζ : ℕ → Step, BeadGood ζ → ∀ m : ℕ, ζ ∈ quadA (m + 1) → ζ ∈ quadB (m + 1) →
    (∀ j, 1 ≤ j → j ≤ m → ¬(ζ ∈ quadA j ∧ ζ ∈ quadB j)) →
    ∀ ℓ r : ℕ, ((ZwalkN ζ m).1 + 1).toNat = ℓ → (1 - (ZwalkN ζ m).2).toNat = r →
      ∃ M' : Rep (m + 1) ℓ r, Nonempty (KIso (stageN ζ m) M'.1) ∧
        firstBead ζ = some (⟨m + 1, ℓ, r, Quotient.mk (isoSetoid (m + 1) ℓ r) M'⟩ : MAll)

/-- G7 (S314.2, bead criterion), geometric link: if the stage map `m_{0,m}` at an `A_{m+1} ∩ B_{m+1}` time
represents a bead, there is no earlier `A_j ∩ B_j` time (a cut vertex `λ̂_j^-`, `j ≤ m`, would lie on both
boundary paths of the bead). -/
def BeadNoEarlierCut : Prop :=
  ∀ ζ : ℕ → Step, BeadGood ζ → ∀ m : ℕ, ζ ∈ quadA (m + 1) → ζ ∈ quadB (m + 1) →
    ∀ {n ℓ r : ℕ} (M : Rep n ℓ r), IsBead M.1 → KReps (stageN ζ m) (Quotient.mk (isoSetoid n ℓ r) M) →
      ∀ j, 1 ≤ j → j ≤ m → ¬(ζ ∈ quadA j ∧ ζ ∈ quadB j)

theorem range_map_eq_of_cyl {w : List Step} {ζ : ℕ → Step}
    (hζ : ∀ i (h : i < (w ++ [Step.east]).length), ζ i = (w ++ [Step.east])[i]) :
    (List.range w.length).map ζ = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have := hζ i (by simp; omega)
    rw [this, List.getElem_append_left]

theorem east_of_cyl {w : List Step} {ζ : ℕ → Step}
    (hζ : ∀ i (h : i < (w ++ [Step.east]).length), ζ i = (w ++ [Step.east])[i]) :
    ζ w.length = Step.east := by
  have := hζ w.length (by simp)
  simpa using this

theorem exists_first_AB {ζ : ℕ → Step} (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) :
    ∃ m : ℕ, ζ ∈ quadA (m + 1) ∧ ζ ∈ quadB (m + 1) ∧
      ∀ j, 1 ≤ j → j ≤ m → ¬(ζ ∈ quadA j ∧ ζ ∈ quadB j) := by
  classical
  have hex : ∃ T, 1 ≤ T ∧ ζ ∈ quadA T ∧ ζ ∈ quadB T := hinf.nonempty
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex - 1, ?_, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel h1]
  · rwa [Nat.sub_add_cancel h1]
  · intro j hj1 hjm hj
    exact Nat.find_min hex (show j < Nat.find hex by omega) ⟨hj1, hj⟩

theorem cyl_of_prefix {w : List Step} {ζ : ℕ → Step} (h : (List.range w.length).map ζ = w)
    (hz : ζ w.length = Step.east) :
    ∀ i (hi : i < (w ++ [Step.east]).length), ζ i = (w ++ [Step.east])[i] := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i w.length with h1 | h1
  · rw [List.getElem_append_left h1]
    have := congrArg (fun l => l[i]?) h
    simpa [h1] using this
  · have : i = w.length := by omega
    subst this
    simpa using hz

theorem beadCriterion_of_links (hlink : BeadStageLink) (hcut : BeadNoEarlierCut)
    (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    {n ℓ r : ℕ} (M : Rep n ℓ r) (hM : IsBead M.1) : BeadCriterion μ M := by
  intro w hw hK
  filter_upwards [ae_beadGood W hμ] with ζ hζ
  obtain ⟨hℓ, hr⟩ := one_le_left_right M
  constructor
  · -- `firstBead ζ = d` forces the cylinder and `B_n`
    intro hfb
    obtain ⟨hL, hinf⟩ := hζ
    obtain ⟨m, hmA, hmB, hmin⟩ := exists_first_AB hinf
    obtain ⟨M', ⟨K'⟩, hfb'⟩ := hlink ζ ⟨hL, hinf⟩ m hmA hmB hmin _ _ rfl rfl
    rw [hfb] at hfb'
    have hinj := Option.some.inj hfb'
    obtain ⟨hn, h2⟩ := Sigma.mk.inj hinj
    subst hn
    obtain ⟨hl0, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
    subst hl0
    obtain ⟨hr0, h4⟩ := Sigma.mk.inj (eq_of_heq h3)
    subst hr0
    have hMM : (Quotient.mk (isoSetoid _ _ _) M' : Mnlr _ _ _) = Quotient.mk (isoSetoid _ _ _) M :=
      (eq_of_heq h4).symm
    have hz : ζ m = Step.east := by simpa using step_east_of_quadA (n := m + 1) (by omega) hmA
    have hcw := isConeWalk_of_quadA hL hmA hz
    have hKu : KReps (runSteps ((List.range m).map ζ)) (Quotient.mk (isoSetoid _ _ _) M) := by
      rw [← stageN_eq_runSteps]
      exact ⟨M', hMM, ⟨K'⟩⟩
    have hweq := Thm25.inj_cone hℓ hr (w := (⟨(List.range m).map ζ, hcw⟩ : ConeWalk _ _ _))
      (w' := (⟨w, hw⟩ : ConeWalk _ _ _)) hKu hK
    have hu : (List.range m).map ζ = w := congrArg Subtype.val hweq
    have hlen : w.length = m := by rw [← hu]; simp
    refine ⟨cyl_of_prefix (by rw [hlen]; exact hu) (by rw [hlen]; exact hz), hmB⟩
  · rintro ⟨hcyl, hB⟩
    obtain ⟨hL, hinf⟩ := hζ
    have hw' := hw
    obtain ⟨hn, hend, hcone⟩ := hw'
    subst hn
    have hA := quadA_of_cone_cyl hw hcyl
    have hz := east_of_cyl hcyl
    have hrange := range_map_eq_of_cyl hcyl
    have hstage : stageN ζ w.length = runSteps w := by rw [stageN_eq_runSteps, hrange]
    have hKs : KReps (stageN ζ w.length) (Quotient.mk (isoSetoid _ _ _) M) := by
      rw [hstage]; exact hK
    have hmin := hcut ζ ⟨hL, hinf⟩ w.length hA hB M hM hKs
    have hZ : ZwalkN ζ w.length = partSum w w.length := by
      rw [partSum_cone_cyl (n := w.length + 1) (ℓ := ℓ) (r := r) hcyl (Nat.le_succ _),
        partSum_append_le w _ le_rfl]
    rw [hend] at hZ
    obtain ⟨M', ⟨K'⟩, hfb'⟩ := hlink ζ ⟨hL, hinf⟩ w.length hA hB hmin ℓ r
      (by rw [hZ]; simp) (by rw [hZ]; simp)
    have hc1 := (kreps_iff_coneEquiv hℓ hr (⟨w, hw⟩ : ConeWalk _ _ _) (Quotient.mk (isoSetoid _ _ _) M')).mp
      ⟨M', rfl, ⟨by rw [← hstage]; exact K'⟩⟩
    have hc2 := (kreps_iff_coneEquiv hℓ hr (⟨w, hw⟩ : ConeWalk _ _ _) (Quotient.mk (isoSetoid _ _ _) M)).mp hK
    rw [hfb', hc1.symm.trans hc2]

/-- **Lemma 3.14 from the two geometric links** (conditional helper, not the anchor): the conclusion of the frozen
`lemma_3_14`, given `BeadStageLink` and `BeadNoEarlierCut`. -/
theorem lemma_3_14_of_links (hlink : BeadStageLink) (hcut : BeadNoEarlierCut)
    (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (n ℓ r : ℕ) (M : Rep n ℓ r)
    (hM : IsBead M.1) :
    μ {ζ | firstBead ζ = some (⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M⟩ : MAll)} =
      W.nu {Step.east} ^ (n - ∑ᶠ p : ℕ+ × ℕ+, faceCount M.1 M.2.1.noMissing p.1 p.2) *
        ∏ᶠ p : ℕ+ × ℕ+, W.nu {Step.face ((p.2 : ℕ) - 1) ((p.1 : ℕ) - 1)} ^
          faceCount M.1 M.2.1.noMissing p.1 p.2 :=
  lemma_3_14_of_beadCriterion W μ hμ M (beadCriterion_of_links hlink hcut W hμ M hM)

end BipolarBusemann.Internal.Quadrant

end
