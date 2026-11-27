module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.BipolarBoundaryData
public import BipolarBusemann.Internal.KMSW.QMap
public import BipolarBusemann.Internal.KMSW.QIso
public import BipolarBusemann.Internal.KMSW.GlueCyc
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# Transport of the marked-map class along `QIso` (packet K4b, deliverable 1), part 1

The combinatorial part: a `QIso` commutes with the rotation, preserves planarity (connectedness and Euler
characteristic), acyclicity, sources and sinks of the completed maps.  (The completed maps have no missing edges;
since `QIso` does not carry the data `B.missing` and `B.outer`, the transport theorem in `GlueIsoQ` takes the
two facts `¬ N.B.missing d` and `N.B.outer ∈ N.outerList` as hypotheses.)
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

omit [DecidableEq D] [DecidableEq E] in
/-- Two permutations intertwined by a bijection have the same cycle relation. -/
theorem sameCycle_iff_of_comm {f : Equiv.Perm D} {g : Equiv.Perm E} (e : D ≃ E)
    (h : ∀ x, e (f x) = g (e x)) (x y : D) : f.SameCycle x y ↔ g.SameCycle (e x) (e y) := by
  have hp : ∀ (k : ℕ) x, e ((f ^ k) x) = (g ^ k) (e x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, h, ih, pow_succ', Equiv.Perm.mul_apply]
  constructor
  · intro hxy
    obtain ⟨k, -, hk⟩ := hxy.exists_pow_eq'
    exact ⟨k, by rw [zpow_natCast, ← hp, hk]⟩
  · intro hxy
    obtain ⟨k, -, hk⟩ := hxy.exists_pow_eq'
    refine ⟨k, ?_⟩
    rw [zpow_natCast]
    apply e.injective
    rw [hp, hk]

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
theorem comm_symm {f : Equiv.Perm D} {g : Equiv.Perm E} (e : D ≃ E) (h : ∀ x, e (f x) = g (e x))
    (x : D) : e (f.symm x) = g.symm (e x) := by
  rw [Equiv.eq_symm_apply, ← h, Equiv.apply_symm_apply]

namespace QIso

variable {M : QMap D} {N : QMap E} (I : QIso M N)

theorem rot_comm (d : D) :
    I.e (M.B.toCombinatorialMap.rot d) = N.B.toCombinatorialMap.rot (I.e d) := by
  set y := M.B.toCombinatorialMap.rot d with hy
  have h1 : M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv y) = d := by
    show M.B.toCombinatorialMap.rot⁻¹ (M.B.toCombinatorialMap.edgeInv
      (M.B.toCombinatorialMap.edgeInv y)) = d
    rw [M.B.toCombinatorialMap.edgeInv_invol, hy]; simp
  have h2 := I.phi_comm (M.B.toCombinatorialMap.edgeInv y)
  rw [h1, I.edgeInv_comm] at h2
  have h3 : N.B.toCombinatorialMap.faceSucc (N.B.toCombinatorialMap.edgeInv (I.e y)) =
      N.B.toCombinatorialMap.rot⁻¹ (I.e y) := by
    show N.B.toCombinatorialMap.rot⁻¹ (N.B.toCombinatorialMap.edgeInv
      (N.B.toCombinatorialMap.edgeInv (I.e y))) = _
    rw [N.B.toCombinatorialMap.edgeInv_invol]
  rw [h3] at h2
  rw [h2]; simp

/-- The vertex bijection of a `QIso`. -/
noncomputable def vtx : MapVertex M.B ≃ MapVertex N.B :=
  Quotient.congr I.e (fun x y => sameCycle_iff_of_comm I.e I.rot_comm x y)

theorem vtx_mk (d : D) :
    I.vtx (Quotient.mk (Equiv.Perm.SameCycle.setoid M.B.toCombinatorialMap.rot) d) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid N.B.toCombinatorialMap.rot) (I.e d) := rfl

theorem vtx_tail (d : D) : I.vtx (dartTailVertex M.B d) = dartTailVertex N.B (I.e d) := rfl

theorem vtx_head (d : D) : I.vtx (dartHeadVertex M.B d) = dartHeadVertex N.B (I.e d) := by
  show Quotient.mk _ (I.e (M.B.toCombinatorialMap.edgeInv d)) = _
  rw [I.edgeInv_comm]; rfl

theorem isPlanar (I : QIso M N) (h : M.B.toCombinatorialMap.IsPlanar) : N.B.toCombinatorialMap.IsPlanar := by
  classical
  obtain ⟨hc, he⟩ := h
  refine ⟨?_, ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := I.e.surjective a
    obtain ⟨y, rfl⟩ := I.e.surjective b
    refine Relation.ReflTransGen.lift I.e (fun u v huv => ?_) x y (hc x y)
    rcases huv with h | h | h | h <;> subst h
    · exact Or.inl (I.rot_comm u)
    · exact Or.inr (Or.inl (comm_symm I.e I.rot_comm u))
    · exact Or.inr (Or.inr (Or.inl (I.edgeInv_comm u)))
    · exact Or.inr (Or.inr (Or.inr (comm_symm I.e I.edgeInv_comm u)))
  · have hv : M.B.toCombinatorialMap.numVertices = N.B.toCombinatorialMap.numVertices := by
      unfold CombinatorialMap.numVertices
      convert Fintype.card_congr I.vtx using 2
    have hed : M.B.toCombinatorialMap.numEdges = N.B.toCombinatorialMap.numEdges := by
      unfold CombinatorialMap.numEdges
      exact (@Nat.card_eq_fintype_card _ _).symm.trans
        ((Nat.card_congr (Quotient.congr I.e
          (fun x y => sameCycle_iff_of_comm I.e I.edgeInv_comm x y))).trans
          (@Nat.card_eq_fintype_card _ _))
    have hf : M.B.toCombinatorialMap.numFaces = N.B.toCombinatorialMap.numFaces := by
      unfold CombinatorialMap.numFaces
      exact (@Nat.card_eq_fintype_card _ _).symm.trans
        ((Nat.card_congr (Quotient.congr I.e
          (fun x y => sameCycle_iff_of_comm I.e I.phi_comm x y))).trans
          (@Nat.card_eq_fintype_card _ _))
    unfold CombinatorialMap.eulerChar at he ⊢
    rw [← hv, ← hed, ← hf]
    exact he

variable (hM : ∀ d, ¬ M.B.missing d) (hN : ∀ d, ¬ N.B.missing d)
include I hM hN

theorem directedStep_iff (a b : MapVertex M.B) :
    M.B.directedStep a b ↔ N.B.directedStep (I.vtx a) (I.vtx b) := by
  constructor
  · rintro ⟨d, -, ht, rfl, rfl⟩
    exact ⟨I.e d, hN _, (I.tail_iff d).mpr ht, rfl, by rw [← I.edgeInv_comm]; rfl⟩
  · rintro ⟨d', -, ht, hd1, hd2⟩
    obtain ⟨d, rfl⟩ := I.e.surjective d'
    refine ⟨d, hM _, (I.tail_iff d).mp ht, ?_, ?_⟩
    · apply I.vtx.injective
      rw [← hd1]; rfl
    · apply I.vtx.injective
      rw [← hd2, ← I.edgeInv_comm]; rfl

theorem isAcyclic (h : M.B.IsAcyclic) : N.B.IsAcyclic := by
  intro w hw
  have := Relation.TransGen.lift (p := M.B.directedStep) I.vtx.symm (fun a b hab =>
    (I.directedStep_iff hM hN (I.vtx.symm a) (I.vtx.symm b)).mpr (by simpa using hab)) w w hw
  exact h _ this

theorem isSrc_iff (v : MapVertex M.B) :
    FaceShape.IsSrc N.B (I.vtx v) ↔ FaceShape.IsSrc M.B v := by
  unfold FaceShape.IsSrc
  constructor
  · rintro hn ⟨u, hu⟩
    exact hn ⟨I.vtx u, (I.directedStep_iff hM hN u v).mp hu⟩
  · rintro hn ⟨u, hu⟩
    apply hn
    refine ⟨I.vtx.symm u, (I.directedStep_iff hM hN _ _).mpr ?_⟩
    simpa using hu

theorem isSnk_iff (v : MapVertex M.B) :
    FaceShape.IsSnk N.B (I.vtx v) ↔ FaceShape.IsSnk M.B v := by
  unfold FaceShape.IsSnk
  constructor
  · rintro hn ⟨u, hu⟩
    exact hn ⟨I.vtx u, (I.directedStep_iff hM hN v u).mp hu⟩
  · rintro hn ⟨u, hu⟩
    apply hn
    refine ⟨I.vtx.symm u, (I.directedStep_iff hM hN _ _).mpr ?_⟩
    simpa using hu

end QIso

end QMap

end BipolarBusemann

end
