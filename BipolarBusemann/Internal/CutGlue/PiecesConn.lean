module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesFaces
public import BipolarBusemann.Internal.CutGlue.PiecesVertices

/-!
# The cut pieces are connected (packet CG5, part 5)

Let `M'` be a restriction of the bipolar map `M` to `SideDarts M P c`.  Every dart of the closed side
is joined to a dart of `P` by steps of the connectivity relation of `M'`:

* the darts of `P` and their reverses form a chain (consecutive darts at the same vertex of `M`, hence
  at the same vertex of `M'`);
* the darts of the external face of colour `c` form a run of consecutive face successors starting
  at a pole;
* every other dart of the side is reached from these seeds by the closure steps `LStep`/`RStep`
  of CG23, each of which is a face step of `M'` (inner darts keep their cycle) or an edge step.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

/-- The connectivity relation of a map. -/
def MapConn {D : Type*} [Fintype D] [DecidableEq D] (M : DirectedMapWithMissing D) : D → D → Prop :=
  Relation.ReflTransGen
    (fun x y : D => y = M.rot x ∨ y = M.rot.symm x ∨ y = M.edgeInv x ∨ y = M.edgeInv.symm x)

section ConnBasic

variable {D : Type*} [Fintype D] [DecidableEq D] (M : DirectedMapWithMissing D)

theorem isConnected_iff_conn : M.toCombinatorialMap.IsConnected ↔ ∀ a b, MapConn M a b := Iff.rfl

theorem conn_rot (x : D) : MapConn M x (M.rot x) := Relation.ReflTransGen.single (Or.inl rfl)

theorem conn_edgeInv (x : D) : MapConn M x (M.edgeInv x) :=
  Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl rfl)))

theorem conn_rot_symm (x : D) : MapConn M x (M.rot.symm x) :=
  Relation.ReflTransGen.single (Or.inr (Or.inl rfl))

theorem conn_symm {a b : D} (h : MapConn M a b) : MapConn M b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ?_) ih
    rcases hstep with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inl (by simp)))

theorem conn_trans {a b c : D} (h₁ : MapConn M a b) (h₂ : MapConn M b c) : MapConn M a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem conn_faceSucc (x : D) : MapConn M x (M.toCombinatorialMap.faceSucc x) :=
  conn_trans M (conn_edgeInv M x) (conn_rot_symm M _)

theorem conn_of_sameCycle [Finite D] {a b : D} (h : M.rot.SameCycle a b) : MapConn M a b := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact conn_trans M ih (conn_rot M _)

end ConnBasic

end CutGlue

end BipolarBusemann

end
