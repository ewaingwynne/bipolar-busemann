/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.IsoBasic

/-!
# Relabelling the darts of a directed map

For a bijection `e : Fin N ≃ Fin N'`, `CutGlue.relabel e M` is the directed map on `Fin N'`
obtained by transporting all structure along `e`; `CutGlue.relabelIso e M : DIso M (relabel e M)`
is the canonical isomorphism.  Used for non-vacuity examples of the `DIso` transport lemmas.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N N' : ℕ}

theorem permCongr_symm_apply (e : Fin N ≃ Fin N') (p : Equiv.Perm (Fin N)) (y : Fin N') :
    (e.permCongr p).symm y = e (p.symm (e.symm y)) := by
  rw [Equiv.symm_apply_eq]
  simp

/-- The combinatorial map transported along a dart bijection. -/
def relabelCM (e : Fin N ≃ Fin N') (C : CombinatorialMap (Fin N)) : CombinatorialMap (Fin N') where
  edgeInv := e.permCongr C.edgeInv
  edgeInv_invol d := by simp [C.edgeInv_invol]
  edgeInv_ne d := by
    intro h
    apply C.edgeInv_ne (e.symm d)
    have := congrArg e.symm h
    simpa using this
  rot := e.permCongr C.rot

theorem faceSucc_relabelCM (e : Fin N ≃ Fin N') (C : CombinatorialMap (Fin N)) (x : Fin N) :
    (relabelCM e C).faceSucc (e x) = e (C.faceSucc x) := by
  change (relabelCM e C).rot.symm ((relabelCM e C).edgeInv (e x)) = e (C.rot.symm (C.edgeInv x))
  simp only [relabelCM, permCongr_symm_apply]
  simp

theorem isOuter_relabelCM (e : Fin N ≃ Fin N') (C : CombinatorialMap (Fin N)) (o d : Fin N) :
    CombinatorialMap.IsOuter (relabelCM e C) (e o) (e d) ↔ CombinatorialMap.IsOuter C o d := by
  unfold CombinatorialMap.IsOuter
  exact (sameCycle_iff_of_semiconj e C.faceSucc (relabelCM e C).faceSucc
    (fun x => (faceSucc_relabelCM e C x).symm) o d).symm

/-- The directed map transported along a dart bijection. -/
def relabel (e : Fin N ≃ Fin N') (M : DirectedMapWithMissing (Fin N)) :
    DirectedMapWithMissing (Fin N') where
  toCombinatorialMap := relabelCM e M.toCombinatorialMap
  missing d := M.missing (e.symm d)
  missing_edgeInv d := by
    have := M.missing_edgeInv (e.symm d)
    simpa [relabelCM] using this
  tail d := M.tail (e.symm d)
  tail_iff d hd := by
    have := M.tail_iff (e.symm d) hd
    simpa [relabelCM] using this
  tail_missing d hd := M.tail_missing (e.symm d) hd
  outer := e M.outer
  missing_outer d hd := by
    rcases M.missing_outer (e.symm d) hd with h | h
    · left
      have := (isOuter_relabelCM e M.toCombinatorialMap M.outer (e.symm d)).mpr h
      simpa using this
    · right
      have := (isOuter_relabelCM e M.toCombinatorialMap M.outer (M.edgeInv (e.symm d))).mpr h
      simpa [relabelCM] using this

/-- The canonical isomorphism from a map to its relabelling. -/
def relabelIso (e : Fin N ≃ Fin N') (M : DirectedMapWithMissing (Fin N)) :
    DIso M (relabel e M) where
  e := e
  edgeInv d := by simp [relabel, relabelCM]
  rot d := by simp [relabel, relabelCM]
  missing d := by simp [relabel]
  tail d := by simp [relabel]
  outer d := by
    change _ ↔ CombinatorialMap.IsOuter (relabelCM e M.toCombinatorialMap) (e M.outer) (e d)
    exact (isOuter_relabelCM e M.toCombinatorialMap M.outer d).symm

end CutGlue

end BipolarBusemann
