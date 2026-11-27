module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QMap

/-!
# Isomorphisms of marked maps (packet K4a)

`QIso M N` is a bijection of darts commuting with the edge involution, the face permutation, the orientation
and the missing set, and mapping the four boundary lists elementwise.  (The marked dart `B.outer` is not part
of the data: under `IsQ` it is just a dart of the external face.)
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D E F : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F]

/-- An isomorphism of marked maps. -/
structure QIso (M : QMap D) (N : QMap E) where
  e : D ≃ E
  edgeInv_comm : ∀ d, e (M.B.edgeInv d) = N.B.edgeInv (e d)
  phi_comm : ∀ d, e (M.B.toCombinatorialMap.faceSucc d) = N.B.toCombinatorialMap.faceSucc (e d)
  tail_iff : ∀ d, N.B.tail (e d) ↔ M.B.tail d
  miss_iff : ∀ d, N.miss (e d) ↔ M.miss d
  UL_eq : N.UL = M.UL.map e
  UR_eq : N.UR = M.UR.map e
  LR_eq : N.LR = M.LR.map e
  LL_eq : N.LL = M.LL.map e

namespace QIso

/-- The identity isomorphism. -/
def refl (M : QMap D) : QIso M M where
  e := Equiv.refl D
  edgeInv_comm := fun _ => rfl
  phi_comm := fun _ => rfl
  tail_iff := fun _ => Iff.rfl
  miss_iff := fun _ => Iff.rfl
  UL_eq := by simp
  UR_eq := by simp
  LR_eq := by simp
  LL_eq := by simp

variable {M : QMap D} {N : QMap E} {P : QMap F}

/-- The inverse isomorphism. -/
def symm (I : QIso M N) : QIso N M where
  e := I.e.symm
  edgeInv_comm := fun d => by
    apply I.e.injective
    rw [I.edgeInv_comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  phi_comm := fun d => by
    apply I.e.injective
    rw [I.phi_comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  tail_iff := fun d => by
    rw [← I.tail_iff (I.e.symm d), Equiv.apply_symm_apply]
  miss_iff := fun d => by
    rw [← I.miss_iff (I.e.symm d), Equiv.apply_symm_apply]
  UL_eq := by rw [I.UL_eq, List.map_map]; simp
  UR_eq := by rw [I.UR_eq, List.map_map]; simp
  LR_eq := by rw [I.LR_eq, List.map_map]; simp
  LL_eq := by rw [I.LL_eq, List.map_map]; simp

/-- The composite of two isomorphisms. -/
def trans (I : QIso M N) (J : QIso N P) : QIso M P where
  e := I.e.trans J.e
  edgeInv_comm := fun d => by
    simp only [Equiv.trans_apply]; rw [I.edgeInv_comm, J.edgeInv_comm]
  phi_comm := fun d => by
    simp only [Equiv.trans_apply]; rw [I.phi_comm, J.phi_comm]
  tail_iff := fun d => by
    simp only [Equiv.trans_apply]; rw [J.tail_iff, I.tail_iff]
  miss_iff := fun d => by
    simp only [Equiv.trans_apply]; rw [J.miss_iff, I.miss_iff]
  UL_eq := by rw [J.UL_eq, I.UL_eq, List.map_map]; rfl
  UR_eq := by rw [J.UR_eq, I.UR_eq, List.map_map]; rfl
  LR_eq := by rw [J.LR_eq, I.LR_eq, List.map_map]; rfl
  LL_eq := by rw [J.LL_eq, I.LL_eq, List.map_map]; rfl

end QIso

end QMap

end BipolarBusemann

end
