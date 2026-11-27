module

public import BipolarBusemann.Internal.CutGlue.SideSets
public import BipolarBusemann.Internal.CutGlue.ExampleTwoEdge

/-!
# Non-vacuity for packets CG2 and CG3: the two-edge path map

On `TwoEdge.chain` (the directed path `s → m → t`, one face) we prove `IsBipolar`, that `[0, 2]` is a
simple source-sink path, the explicit colouring `d ∈ {0, 2}`, and the side sets: both closures
`LeftFaces`, `RightFaces` are empty and both `SideDarts` are everything (the seam is everything).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

namespace TwoEdge

theorem faceSucc_sameCycle : ∀ d e : Fin 4, chain.toCombinatorialMap.faceSucc.SameCycle d e := by
  decide

theorem isOuter (d : Fin 4) : chain.IsOuter d := faceSucc_sameCycle 0 d

noncomputable def vEquiv : CombinatorialMap.VertexQuotient chain.toCombinatorialMap ≃ Fin 3 where
  toFun v := ⟨rank v, Nat.lt_succ_of_le (rank_le v)⟩
  invFun i := Quotient.mk _ (![0, 1, 3] i)
  left_inv v := by
    induction v using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      fin_cases a <;> (change chain.rot.SameCycle _ _; decide)
  right_inv i := by fin_cases i <;> rfl

theorem numVertices_chain : chain.toCombinatorialMap.numVertices = 3 := by
  classical
  unfold CombinatorialMap.numVertices
  rw [Fintype.card_eq_nat_card, Nat.card_congr vEquiv]; simp

theorem numFaces_chain : chain.toCombinatorialMap.numFaces = 1 := by
  classical
  unfold CombinatorialMap.numFaces
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk _ 0, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | _ a => exact (Quotient.sound (faceSucc_sameCycle 0 a)).symm

theorem numEdges_chain : chain.toCombinatorialMap.numEdges = 2 := by
  have := CombinatorialMap.two_mul_numEdges chain.toCombinatorialMap
  simp at this; omega

theorem connected_chain : chain.toCombinatorialMap.IsConnected := by
  let R : Fin 4 → Fin 4 → Prop := fun x y =>
    y = chain.rot x ∨ y = chain.rot.symm x ∨ y = chain.edgeInv x ∨ y = chain.edgeInv.symm x
  have s : ∀ x y : Fin 4, R x y → Relation.ReflTransGen R x y := fun x y h => .single h
  have a01 := s 0 1 (by decide)
  have a12 := s 1 2 (by decide)
  have a23 := s 2 3 (by decide)
  have a10 := s 1 0 (by decide)
  have a21 := s 2 1 (by decide)
  have a32 := s 3 2 (by decide)
  have b : ∀ e, Relation.ReflTransGen R 0 e := by
    intro e; fin_cases e
    · exact .refl
    · exact a01
    · exact a01.trans a12
    · exact (a01.trans a12).trans a23
  have g : ∀ e, Relation.ReflTransGen R e 0 := by
    intro e; fin_cases e
    · exact .refl
    · exact a10
    · exact a21.trans a10
    · exact (a32.trans a21).trans a10
  intro d e
  exact (g d).trans (b e)

theorem isPlanar_chain : chain.toCombinatorialMap.IsPlanar := by
  refine ⟨connected_chain, ?_⟩
  simp [CombinatorialMap.eulerChar, numVertices_chain, numFaces_chain, numEdges_chain]

theorem mk_eq (a b : Fin 4) (h : chain.rot.SameCycle a b) :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid chain.rot) a : MapVertex chain) = Quotient.mk _ b :=
  Quotient.sound h

theorem isBipolar : IsBipolar chain where
  noMissing d := by simp [chain]
  planar := isPlanar_chain
  acyclic v hv := by
    have : ∀ w, Relation.TransGen chain.directedStep v w → rank v < rank w := by
      intro w hw
      induction hw with
      | single h => rw [rank_step h]; omega
      | tail _ h ih => rw [rank_step h] at *; omega
    exact absurd (this v hv) (lt_irrefl _)
  exists_source := by
    refine ⟨srcV, isSource_src, fun w hw => ?_⟩
    induction w using Quotient.inductionOn with
    | _ a =>
      fin_cases a
      · rfl
      · exact absurd ⟨srcV, 0, by simp [chain], by simp [chain], rfl, rfl⟩ hw
      · refine absurd ⟨srcV, 0, by simp [chain], by simp [chain], rfl, ?_⟩ hw
        exact mk_eq _ _ (by decide)
      · exact absurd ⟨dartTailVertex chain 2, 2, by simp [chain], by simp [chain], rfl, rfl⟩ hw
  exists_sink := by
    refine ⟨snkV, isSink_snk, fun w hw => ?_⟩
    induction w using Quotient.inductionOn with
    | _ a =>
      fin_cases a
      · exact absurd ⟨dartHeadVertex chain 0, 0, by simp [chain], by simp [chain], rfl, rfl⟩ hw
      · refine absurd ⟨dartHeadVertex chain 2, 2, by simp [chain], by simp [chain], ?_, rfl⟩ hw
        exact mk_eq _ _ (by decide)
      · exact absurd ⟨dartHeadVertex chain 2, 2, by simp [chain], by simp [chain], rfl, rfl⟩ hw
      · rfl
  source_outer v _ := by
    induction v using Quotient.inductionOn with
    | _ a => exact ⟨a, isOuter a, rfl⟩
  sink_outer v _ := by
    induction v using Quotient.inductionOn with
    | _ a => exact ⟨a, isOuter a, rfl⟩

theorem isSSPath : IsSSPath chain [0, 2] := by
  refine ⟨srcV, snkV, isSource_src, isSink_snk, isDartPathFromTo_chain, isDartPathFromTo_chain.1, ?_⟩
  apply List.Nodup.of_map rank
  simp [rank_tail, rank_head, pos, chain, Equiv.swap_apply_def]
  decide

theorem isSideColouring : IsSideColouring chain [0, 2] (fun d => decide (d = 0 ∨ d = 2)) := by
  refine ⟨?_, ?_, fun d hd => absurd (isOuter d) hd, fun d hd => ?_⟩
  · intro d hd
    rcases hd with ⟨-, ht, -⟩ | hd
    · simpa [chain] using ht
    · simp at hd; simp [hd]
  · intro d hd
    rcases hd with ⟨-, ht, -⟩ | hd
    · have : ¬ (d = 0 ∨ d = 2) := ht
      simp [this]
    · fin_cases d <;> simp_all [chain, Equiv.swap_apply_def]
  · exfalso; apply hd
    fin_cases d <;> simp [chain, Equiv.swap_apply_def]

theorem leftFaces_empty : LeftFaces chain [0, 2] = ∅ := by
  rw [leftFaces_eq isBipolar isSSPath]
  ext q
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨d, ⟨-, hd⟩, -⟩
  exact hd (isOuter d)

theorem rightFaces_empty : RightFaces chain [0, 2] = ∅ := by
  rw [rightFaces_eq isBipolar isSSPath]
  ext q
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨d, ⟨-, hd⟩, -⟩
  exact hd (isOuter d)

theorem sideDarts_inter_eq :
    SideDarts chain [0, 2] true ∩ SideDarts chain [0, 2] false = Set.univ := by
  rw [sideDarts_inter isBipolar isSSPath]
  refine Set.eq_univ_of_forall fun d => ?_
  fin_cases d <;> simp [chain, Equiv.swap_apply_def]

theorem sideDarts_union_eq :
    SideDarts chain [0, 2] true ∪ SideDarts chain [0, 2] false = Set.univ :=
  sideDarts_union isBipolar isSSPath

end TwoEdge

end CutGlue

end BipolarBusemann

end
