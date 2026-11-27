/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Geodesic.IsRestriction
public import BipolarBusemann.Internal.CutGlue.SeamGlue

/-!
# The glue of two maps along a seam (packet CG7, part 21): `A` and `B` are restrictions of the glue

The embeddings `iA`, `iB` of the pieces into the glue are restrictions in the sense of
`IsRestriction`: the rotation of a piece is the first return of the rotation of the glue
(`firstRet_A`, `firstRet_B`).  This is the interface used by the later packets (the seam is the
leftmost geodesic of the glue, and cutting the glue along the seam returns the two pieces).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B) {N : ℕ} (e : C.Dart ≃ Fin N)

/-- The embedding of the darts of `A` into the darts of the relabelled glue. -/
def embA : Fin NA ↪ Fin N := ⟨fun a => e (C.iA a), fun _ _ h => C.iA_injective (e.injective h)⟩

/-- The embedding of the darts of `B` into the darts of the relabelled glue. -/
def embB : Fin NB ↪ Fin N := ⟨fun b => e (C.iB b), fun _ _ h => C.iB_injective (e.injective h)⟩

theorem rot_iterate_relabel (k : ℕ) (x : C.Dart) :
    (relabelG e C.glueMap).toCombinatorialMap.rot^[k] (e x) = e (C.rotP^[k] x) :=
  ((Function.Semiconj.iterate_right (f := e) (ga := C.rotP)
    (gb := (relabelG e C.glueMap).toCombinatorialMap.rot) (fun x => (relabelG_rot e C.glueMap x).symm)
    k) x).symm

theorem isRestriction_A : IsRestriction (relabelG e C.glueMap) A (C.embA e) := by
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · change e (C.iA (A.toCombinatorialMap.edgeInv d)) =
      (relabelG e C.glueMap).toCombinatorialMap.edgeInv (e (C.iA d))
    rw [relabelG_edgeInv, ← C.alphaP_iA]
    rfl
  · obtain ⟨k, hk0, hk, hmin⟩ := C.firstRet_A d
    refine ⟨k, hk0, ?_, fun j hj hjk hmem => ?_⟩
    · change (relabelG e C.glueMap).toCombinatorialMap.rot^[k] (e (C.iA d)) =
        e (C.iA (A.toCombinatorialMap.rot d))
      rw [C.rot_iterate_relabel e k, hk]
    · obtain ⟨a, ha⟩ := hmem
      apply hmin j hj hjk
      refine ⟨a, ?_⟩
      have h2 : e (C.iA a) = (relabelG e C.glueMap).toCombinatorialMap.rot^[j] (e (C.iA d)) := ha
      rw [C.rot_iterate_relabel e j] at h2
      exact e.injective h2
  · exact ⟨fun h => absurd h (C.nmA d), fun h => absurd h id⟩
  · change A.tail d ↔ C.tailD (e.symm (e (C.iA d)))
    rw [Equiv.symm_apply_apply]
    exact (C.tailD_iA d).symm

theorem isRestriction_B : IsRestriction (relabelG e C.glueMap) B (C.embB e) := by
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · change e (C.iB (B.toCombinatorialMap.edgeInv d)) =
      (relabelG e C.glueMap).toCombinatorialMap.edgeInv (e (C.iB d))
    rw [relabelG_edgeInv, ← C.alphaP_iB]
    rfl
  · obtain ⟨k, hk0, hk, hmin⟩ := C.firstRet_B d
    refine ⟨k, hk0, ?_, fun j hj hjk hmem => ?_⟩
    · change (relabelG e C.glueMap).toCombinatorialMap.rot^[k] (e (C.iB d)) =
        e (C.iB (B.toCombinatorialMap.rot d))
      rw [C.rot_iterate_relabel e k, hk]
    · obtain ⟨a, ha⟩ := hmem
      apply hmin j hj hjk
      refine ⟨a, ?_⟩
      have h2 : e (C.iB a) = (relabelG e C.glueMap).toCombinatorialMap.rot^[j] (e (C.iB d)) := ha
      rw [C.rot_iterate_relabel e j] at h2
      exact e.injective h2
  · exact ⟨fun h => absurd h (C.nmB d), fun h => absurd h id⟩
  · change B.tail d ↔ C.tailD (e.symm (e (C.iB d)))
    rw [Equiv.symm_apply_apply]
    exact (C.tailD_iB d).symm

end SeamCfg

end CutGlue

end BipolarBusemann

end
