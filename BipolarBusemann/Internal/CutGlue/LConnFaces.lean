module

public import BipolarBusemann.Internal.CutGlue.SeparationCover
public import BipolarBusemann.Frozen.Geodesic.SideDarts

/-!
# Face-level dictionary for `LeftFaces`, `RightFaces` (packet CG3, part 1)

`faceOf_eq_iff`, `isOuterFace_faceOf`, and the closure of `LeftFaces`/`RightFaces` under dual
adjacency (`FaceAdj` is symmetric).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem faceOf_eq_iff (d e : Fin N) :
    faceOf M d = faceOf M e ↔ M.toCombinatorialMap.faceSucc.SameCycle d e := by
  unfold faceOf
  exact Quotient.eq

theorem faceOf_faceSucc (d : Fin N) : faceOf M (M.toCombinatorialMap.faceSucc d) = faceOf M d :=
  (faceOf_eq_iff _ _).mpr (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)

theorem isOuterFace_faceOf (d : Fin N) : IsOuterFace M (faceOf M d) ↔ M.IsOuter d := by
  constructor
  · rintro ⟨e, he, ho⟩
    have h1 : M.toCombinatorialMap.faceSucc.SameCycle e d := (faceOf_eq_iff _ _).mp he
    exact ho.trans h1
  · intro h; exact ⟨d, rfl, h⟩

theorem leftFaces_of_adj {P : List (Fin N)} {d : Fin N} (hd : ¬ M.IsOuter d)
    (hdP : d ∉ P) (hαP : M.edgeInv d ∉ P) (hα : ¬ M.IsOuter (M.edgeInv d))
    (h : faceOf M (M.edgeInv d) ∈ LeftFaces M P) : faceOf M d ∈ LeftFaces M P := by
  obtain ⟨_, p, hp, hr⟩ := h
  refine ⟨(isOuterFace_faceOf d).not.mpr hd, p, hp, hr.tail ?_⟩
  exact ⟨M.edgeInv d, rfl, by rw [M.edgeInv_invol], (isOuterFace_faceOf _).not.mpr hα,
    (isOuterFace_faceOf _).not.mpr hd, hαP, by rw [M.edgeInv_invol]; exact hdP⟩

theorem rightFaces_of_adj {P : List (Fin N)} {d : Fin N} (hd : ¬ M.IsOuter d)
    (hdP : d ∉ P) (hαP : M.edgeInv d ∉ P) (hα : ¬ M.IsOuter (M.edgeInv d))
    (h : faceOf M (M.edgeInv d) ∈ RightFaces M P) : faceOf M d ∈ RightFaces M P := by
  obtain ⟨_, p, hp, hr⟩ := h
  refine ⟨(isOuterFace_faceOf d).not.mpr hd, p, hp, hr.tail ?_⟩
  exact ⟨M.edgeInv d, rfl, by rw [M.edgeInv_invol], (isOuterFace_faceOf _).not.mpr hα,
    (isOuterFace_faceOf _).not.mpr hd, hαP, by rw [M.edgeInv_invol]; exact hdP⟩

theorem mem_leftFaces_of_mem {P : List (Fin N)} {p : Fin N} (hp : p ∈ P) (ho : ¬ M.IsOuter p) :
    faceOf M p ∈ LeftFaces M P :=
  ⟨(isOuterFace_faceOf p).not.mpr ho, p, hp, Relation.ReflTransGen.refl⟩

theorem mem_rightFaces_of_mem {P : List (Fin N)} {p : Fin N} (hp : p ∈ P)
    (ho : ¬ M.IsOuter (M.edgeInv p)) : faceOf M (M.edgeInv p) ∈ RightFaces M P :=
  ⟨(isOuterFace_faceOf _).not.mpr ho, p, hp, Relation.ReflTransGen.refl⟩

end CutGlue

end BipolarBusemann

end
