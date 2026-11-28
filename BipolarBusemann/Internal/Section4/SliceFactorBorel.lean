module

public import Mathlib
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instTopologicalSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instBorelSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap
public import BipolarBusemann.Frozen.Local.instCountableBallClass
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceBallClass

/-!
# C3b-factor: `LocalMap` and `Option LocalMap` are standard Borel

* `LocalMap` embeds in `ℕ → BallClass` (discrete countable factors) as a closed subset, with the
  Benjamini-Schramm topology the subspace topology, so it is Polish
  (`polishSpace_localMap`), hence `StandardBorelSpace LocalMap`.
* `Option LocalMap` (discrete `none`) is measurably equivalent to the Borel space
  `LocalMap ⊕ PUnit`, hence standard Borel (`standardBorelSpace_optionLocalMap`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open MeasureTheory TopologicalSpace BipolarBusemann

/-- Transfer of `StandardBorelSpace` along a measurable equivalence. -/
theorem standardBorelSpace_of_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] (e : α ≃ᵐ β) : StandardBorelSpace α := by
  let _ := upgradeStandardBorel β
  let _ : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have hb : BorelSpace α := by
    refine ⟨?_⟩
    rw [borel_comap (f := e), ← eq_borel_upgradeStandardBorel β, e.measurableEmbedding.comap_eq]
  have hp : PolishSpace α := by
    let h : α ≃ₜ β := Equiv.toHomeomorphOfIsInducing e.toEquiv ⟨rfl⟩
    exact h.isClosedEmbedding.polishSpace
  infer_instance

/-- A sum of Borel spaces is a Borel space. -/
theorem borelSpace_sum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β] :
    BorelSpace (α ⊕ β) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s hs
    rw [measurableSet_sum_iff] at hs
    let mB : MeasurableSpace (α ⊕ β) := borel (α ⊕ β)
    have : BorelSpace (α ⊕ β) := ⟨rfl⟩
    have hs' : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext x; rcases x with x | x <;> simp
    rw [hs']
    exact (Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 hs.1).union
      (Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 hs.2)
  · refine MeasurableSpace.generateFrom_le (fun U hU => ?_)
    rw [measurableSet_sum_iff]
    exact ⟨(hU.preimage continuous_inl).measurableSet, (hU.preimage continuous_inr).measurableSet⟩

/-- The Benjamini-Schramm topology on `LocalMap` is induced from the product of discrete
`BallClass`es. -/
theorem localMap_topology_eq :
    (inferInstance : TopologicalSpace LocalMap) =
      @TopologicalSpace.induced LocalMap (ℕ → BallClass) Subtype.val
        (@Pi.topologicalSpace ℕ (fun _ => BallClass) (fun _ => ⊥)) := by
  let _ : TopologicalSpace BallClass := ⊥
  have : DiscreteTopology BallClass := ⟨rfl⟩
  refine le_antisymm ?_ ?_
  · refine continuous_iff_le_induced.1 ?_
    refine continuous_pi (fun r => continuous_discrete_rng.2 (fun c => ?_))
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨r, c, rfl⟩
  · refine le_generateFrom ?_
    rintro _ ⟨r, c, rfl⟩
    exact isOpen_induced_iff.2 ⟨(fun x : ℕ → BallClass => x r) ⁻¹' {c},
      (isOpen_discrete _).preimage (continuous_apply r), rfl⟩

theorem polishSpace_sum_punit (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    PolishSpace (X ⊕ PUnit) := inferInstance

theorem polishSpace_pi_nat (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    PolishSpace (ℕ → X) := inferInstance

/-- `LocalMap` is a Polish space (a closed subset of `ℕ → BallClass`). -/
instance polishSpace_localMap : PolishSpace LocalMap := by
  let _ : TopologicalSpace BallClass := ⊥
  have : DiscreteTopology BallClass := ⟨rfl⟩
  have : PolishSpace BallClass := inferInstance
  have : PolishSpace (ℕ → BallClass) := polishSpace_pi_nat BallClass
  have hind : @Topology.IsInducing LocalMap (ℕ → BallClass) instTopologicalSpaceLocalMap _
      (Subtype.val : LocalMap → (ℕ → BallClass)) := ⟨localMap_topology_eq⟩
  have hclosed : IsClosed (Set.range (Subtype.val : LocalMap → (ℕ → BallClass))) := by
    have : Set.range (Subtype.val : LocalMap → (ℕ → BallClass)) =
        ⋂ r : ℕ, {c : ℕ → BallClass | RestrictRel r (c r) (c (r + 1))} := by
      ext c; simp
    rw [this]
    refine isClosed_iInter (fun r => ?_)
    have hcont : Continuous (fun c : ℕ → BallClass => (c r, c (r + 1))) :=
      (continuous_apply r).prodMk (continuous_apply (r + 1))
    exact (isClosed_discrete {p : BallClass × BallClass | RestrictRel r p.1 p.2}).preimage hcont
  exact (⟨⟨hind, Subtype.val_injective⟩, hclosed⟩ :
    @Topology.IsClosedEmbedding LocalMap (ℕ → BallClass) instTopologicalSpaceLocalMap _
      (Subtype.val : LocalMap → (ℕ → BallClass))).polishSpace

/-- `LocalMap` is standard Borel. -/
instance standardBorelSpace_localMap : StandardBorelSpace LocalMap := inferInstance

/-- `Option LocalMap` (isolated `none`) is measurably equivalent to `LocalMap ⊕ PUnit`. -/
def optionLocalMapEquiv : Option LocalMap ≃ᵐ (LocalMap ⊕ PUnit.{1}) where
  toEquiv := Equiv.optionEquivSumPUnit LocalMap
  measurable_toFun := by
    intro T hT
    change MeasurableSet (Option.some ⁻¹' ((Equiv.optionEquivSumPUnit LocalMap) ⁻¹' T))
    have : Option.some ⁻¹' ((Equiv.optionEquivSumPUnit LocalMap) ⁻¹' T) = Sum.inl ⁻¹' T := rfl
    rw [this]
    exact measurable_inl hT
  measurable_invFun := by
    have hsome : Measurable (Option.some : LocalMap → Option LocalMap) := fun S hS => hS
    have : ((Equiv.optionEquivSumPUnit LocalMap).symm : LocalMap ⊕ PUnit → Option LocalMap) =
        Sum.elim Option.some (fun _ => Option.none) := by
      funext x; rcases x with x | x <;> rfl
    change Measurable ((Equiv.optionEquivSumPUnit LocalMap).symm : LocalMap ⊕ PUnit → Option LocalMap)
    rw [this]
    exact hsome.sumElim measurable_const

/-- `Option LocalMap` is standard Borel. -/
instance standardBorelSpace_optionLocalMap : StandardBorelSpace (Option LocalMap) := by
  have : BorelSpace (LocalMap ⊕ PUnit) := borelSpace_sum
  have : PolishSpace (LocalMap ⊕ PUnit) := polishSpace_sum_punit LocalMap
  have : StandardBorelSpace (LocalMap ⊕ PUnit) := standardBorel_of_polish
  exact standardBorelSpace_of_measurableEquiv optionLocalMapEquiv

end BipolarBusemann.Internal.Section4
