/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.Lemma219MirrorXDP
public import BipolarBusemann.Frozen.Geodesic.SideDarts
public import BipolarBusemann.Frozen.Geodesic.LeftFaces
public import BipolarBusemann.Frozen.Geodesic.RightFaces
public import BipolarBusemann.Frozen.Geodesic.FaceAdj
public import BipolarBusemann.Frozen.Geodesic.IsOuterFace
public import BipolarBusemann.Frozen.Geodesic.faceOf
public import BipolarBusemann.Frozen.Geodesic.IsLeftmostGeodesic
public import BipolarBusemann.Frozen.Geodesic.IsRightmostGeodesic

/-!
# The mirror swaps the sides of a path (packet CG12, part 2)

`sideDarts_mirror`: `SideDarts M.mirror P b = SideDarts M P (!b)`, because the faces of the mirror are
the images of the faces of `M` under `faceEquiv` (a face through `d` in the mirror is the image of the
face through `edgeInv d`), which exchanges the faces left and right of `P`.  Consequently
`IsRightmostGeodesic M.mirror X P ↔ IsLeftmostGeodesic M X P` and conversely.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ}

theorem faceOf_mirror (M : DirectedMapWithMissing (Fin N)) (d : Fin N) :
    faceOf M.mirror d = Mirror.faceEquiv M (faceOf M (M.edgeInv d)) := by
  change Quotient.mk _ d = Quotient.mk _ (M.edgeInv (M.edgeInv d))
  rw [M.toCombinatorialMap.edgeInv_invol]

theorem isOuterFace_mirror (M : DirectedMapWithMissing (Fin N)) (q : MapFace M) :
    IsOuterFace M.mirror (Mirror.faceEquiv M q) ↔ IsOuterFace M q := by
  constructor
  · rintro ⟨d, hd, ho⟩
    refine ⟨M.edgeInv d, ?_, (Mirror.mirror_isOuter_iff M d).mp ho⟩
    rw [faceOf_mirror] at hd
    exact (Mirror.faceEquiv M).injective hd
  · rintro ⟨d, hd, ho⟩
    refine ⟨M.edgeInv d, ?_, (Mirror.mirror_isOuter_iff M _).mpr (by
      rw [M.toCombinatorialMap.edgeInv_invol]; exact ho)⟩
    rw [faceOf_mirror, M.toCombinatorialMap.edgeInv_invol, hd]

theorem faceAdj_mirror (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (q₁ q₂ : MapFace M) :
    FaceAdj M.mirror P (Mirror.faceEquiv M q₁) (Mirror.faceEquiv M q₂) ↔ FaceAdj M P q₁ q₂ := by
  have hinv := M.toCombinatorialMap.edgeInv_invol
  constructor
  · rintro ⟨d, h1, h2, h3, h4, h5, h6⟩
    have hE : ∀ x, M.mirror.edgeInv x = M.edgeInv x := fun _ => rfl
    rw [faceOf_mirror] at h1 h2
    simp only [hE] at h2
    have h1' := (Mirror.faceEquiv M).injective h1
    have h2' := (Mirror.faceEquiv M).injective h2
    rw [hinv] at h2'
    refine ⟨M.edgeInv d, h1', ?_, fun h => h3 ((isOuterFace_mirror M q₁).mpr h),
      fun h => h4 ((isOuterFace_mirror M q₂).mpr h), h6, ?_⟩
    · rw [hinv]; exact h2'
    · rw [hinv]; exact h5
  · rintro ⟨d, h1, h2, h3, h4, h5, h6⟩
    refine ⟨M.edgeInv d, ?_, ?_, fun h => h3 ((isOuterFace_mirror M q₁).mp h),
      fun h => h4 ((isOuterFace_mirror M q₂).mp h), h6, ?_⟩
    · rw [faceOf_mirror, hinv, h1]
    · rw [faceOf_mirror, show M.mirror.edgeInv (M.edgeInv d) = d from hinv d, h2]
    · show M.edgeInv (M.edgeInv d) ∉ P
      rw [hinv]; exact h5

theorem reflTransGen_equiv {α β : Type*} (e : α ≃ β) {r : α → α → Prop} {s : β → β → Prop}
    (h : ∀ x y, s (e x) (e y) ↔ r x y) (a b : α) :
    Relation.ReflTransGen s (e a) (e b) ↔ Relation.ReflTransGen r a b := by
  constructor
  · intro hs
    have := Relation.ReflTransGen.lift e.symm (fun x y hxy => by
      have := (h (e.symm x) (e.symm y)).mp (by simpa using hxy)
      exact this) _ _ hs
    simpa [Function.onFun] using this
  · intro hr
    exact Relation.ReflTransGen.lift e (fun x y hxy => (h x y).mpr hxy) _ _ hr

theorem leftFaces_mirror (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (q : MapFace M) :
    Mirror.faceEquiv M q ∈ LeftFaces M.mirror P ↔ q ∈ RightFaces M P := by
  unfold LeftFaces RightFaces
  simp only [Set.mem_ofPred_eq]
  refine and_congr (not_congr (isOuterFace_mirror M q)) (exists_congr fun d => and_congr Iff.rfl ?_)
  rw [faceOf_mirror]
  exact reflTransGen_equiv (Mirror.faceEquiv M) (fun x y => faceAdj_mirror M P x y) _ _

theorem rightFaces_mirror (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (q : MapFace M) :
    Mirror.faceEquiv M q ∈ RightFaces M.mirror P ↔ q ∈ LeftFaces M P := by
  unfold LeftFaces RightFaces
  simp only [Set.mem_ofPred_eq]
  refine and_congr (not_congr (isOuterFace_mirror M q)) (exists_congr fun d => and_congr Iff.rfl ?_)
  rw [faceOf_mirror]
  have : M.mirror.edgeInv d = M.edgeInv d := rfl
  rw [this, M.toCombinatorialMap.edgeInv_invol]
  exact reflTransGen_equiv (Mirror.faceEquiv M) (fun x y => faceAdj_mirror M P x y) _ _

theorem exists_side_mirror (M : DirectedMapWithMissing (Fin N)) (d : Fin N)
    (L : Set (MapFace M.mirror)) (R : Set (MapFace M))
    (hLR : ∀ q, Mirror.faceEquiv M q ∈ L ↔ q ∈ R) :
    (∃ q ∈ L, ∃ d', faceOf M.mirror d' = q ∧ (d = d' ∨ d = M.mirror.edgeInv d')) ↔
      ∃ q ∈ R, ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d') := by
  have hinv := M.toCombinatorialMap.edgeInv_invol
  constructor
  · rintro ⟨q, hq, d', hd', hd⟩
    obtain ⟨q', rfl⟩ := (Mirror.faceEquiv M).surjective q
    rw [faceOf_mirror] at hd'
    refine ⟨q', (hLR q').mp hq, M.edgeInv d', (Mirror.faceEquiv M).injective hd', ?_⟩
    rcases hd with rfl | rfl
    · right; rw [hinv]
    · left; rfl
  · rintro ⟨q, hq, d', hd', hd⟩
    refine ⟨Mirror.faceEquiv M q, (hLR q).mpr hq, M.edgeInv d', ?_, ?_⟩
    · rw [faceOf_mirror, hinv, hd']
    · rcases hd with rfl | rfl
      · right; show d = M.edgeInv (M.edgeInv d); rw [hinv]
      · left; rfl

theorem sideDarts_mirror (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (b : Bool) :
    SideDarts M.mirror P b = SideDarts M P (!b) := by
  ext d
  unfold SideDarts
  simp only [Set.mem_ofPred_eq]
  have hE : M.mirror.edgeInv = M.edgeInv := rfl
  rw [hE]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  cases b
  · exact exists_side_mirror M d _ _ (rightFaces_mirror M P)
  · exact exists_side_mirror M d _ _ (leftFaces_mirror M P)

theorem isRightmostGeodesic_mirror (X : XDPKind) (M : DirectedMapWithMissing (Fin N))
    (P : List (Fin N)) :
    IsRightmostGeodesic M.mirror X P ↔ IsLeftmostGeodesic M X P := by
  unfold IsRightmostGeodesic IsLeftmostGeodesic
  rw [sideDarts_mirror]
  exact and_congr (isXDPGeodesic_mirror X M P) (forall_congr' fun Q =>
    imp_congr (isXDPGeodesic_mirror X M Q) Iff.rfl)

theorem isLeftmostGeodesic_mirror (X : XDPKind) (M : DirectedMapWithMissing (Fin N))
    (P : List (Fin N)) :
    IsLeftmostGeodesic M.mirror X P ↔ IsRightmostGeodesic M X P := by
  unfold IsRightmostGeodesic IsLeftmostGeodesic
  rw [sideDarts_mirror]
  exact and_congr (isXDPGeodesic_mirror X M P) (forall_congr' fun Q =>
    imp_congr (isXDPGeodesic_mirror X M Q) Iff.rfl)

end CutGlue

end BipolarBusemann

end
