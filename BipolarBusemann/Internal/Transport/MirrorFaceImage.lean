module

public import Mathlib
public import BipolarBusemann.Internal.Transport.MirrorFace
public import BipolarBusemann.Internal.Boundary.FaceEx
public import BipolarBusemann.Frozen.Infinite.LeftFacesPlane
public import BipolarBusemann.Frozen.Infinite.RightFacesPlane

/-!
# Images of the left and right face sets under the mirror face map (packet LL-T4e2, part 2)

For a `MirrorFaceMap F` of `I : MirrorPlaneIso ξ η` and a set `P` of edge times:

* `MirrorFaceMap.adj_iff`: `FaceAdjPlane ξ P x y ↔ FaceAdjPlane η (I.tm '' P) (F.fm y) (F.fm x)`;
* `MirrorFaceMap.leftFaces`: `F.fm '' LeftFacesPlane ξ P = RightFacesPlane η (I.tm '' P)`;
* `MirrorFaceMap.rightFaces`: `F.fm '' RightFacesPlane ξ P = LeftFacesPlane η (I.tm '' P)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

namespace MirrorFaceMap

variable {ξ η : ℤ → Step} {I : MirrorPlaneIso ξ η} (F : MirrorFaceMap I)

theorem mem_faceTimes_left {t : ℤ} {j : ℤ} (h : faceLeftOf ξ t = some j) : j ∈ faceTimes ξ :=
  ⟨t, Or.inl h⟩

theorem mem_faceTimes_right {t : ℤ} {j : ℤ} (h : faceRightOf ξ t = some j) : j ∈ faceTimes ξ :=
  ⟨t, Or.inr h⟩

/-- Adjacency of faces across an edge outside `P` corresponds, with the sides exchanged, to adjacency of the
image faces across an edge outside `I.tm '' P`. -/
theorem adj_iff (hξ : VertexExh ξ) (P : Set ℤ) {x y : ℤ} (hx : x ∈ faceTimes ξ)
    (hy : y ∈ faceTimes ξ) :
    FaceAdjPlane ξ P x y ↔ FaceAdjPlane η (I.tm '' P) (F.fm y) (F.fm x) := by
  constructor
  · rintro ⟨t, htP, hl, hr⟩
    exact ⟨I.tm t, fun ⟨u, hu, he⟩ => htP (I.tm.injective he ▸ hu), F.faceRight t y hr,
      F.faceLeft t x hl⟩
  · rintro ⟨s, hs, hl, hr⟩
    set t := I.tm.symm s with ht
    have hst : I.tm t = s := I.tm.apply_symm_apply s
    obtain ⟨x', hx'⟩ := faceLeftOf_exists hξ t
    obtain ⟨y', hy'⟩ := faceRightOf_exists hξ t
    have e1 := F.faceLeft t x' hx'
    have e2 := F.faceRight t y' hy'
    rw [hst] at e1 e2
    have h1 : F.fm x' = F.fm x := by rw [← Option.some.inj (e1.symm.trans hr)]
    have h2 : F.fm y' = F.fm y := by rw [← Option.some.inj (e2.symm.trans hl)]
    have ex : x' = x := F.fm_bij.injOn (mem_faceTimes_left hx') hx h1
    have ey : y' = y := F.fm_bij.injOn (mem_faceTimes_right hy') hy h2
    subst ex; subst ey
    exact ⟨t, fun htP => hs ⟨t, htP, hst⟩, hx', hy'⟩

/-- The symmetric adjacency relation is transported by `fm`. -/
theorem rel_iff (hξ : VertexExh ξ) (P : Set ℤ) {x y : ℤ} (hx : x ∈ faceTimes ξ)
    (hy : y ∈ faceTimes ξ) :
    (FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) ↔
      (FaceAdjPlane η (I.tm '' P) (F.fm x) (F.fm y) ∨
        FaceAdjPlane η (I.tm '' P) (F.fm y) (F.fm x)) := by
  rw [F.adj_iff hξ P hx hy, F.adj_iff hξ P hy hx]
  exact or_comm

theorem adj_mem {P : Set ℤ} {x y : ℤ} (h : FaceAdjPlane ξ P x y) :
    x ∈ faceTimes ξ ∧ y ∈ faceTimes ξ := by
  obtain ⟨t, -, hl, hr⟩ := h
  exact ⟨mem_faceTimes_left hl, mem_faceTimes_right hr⟩

/-- Reachability by dual adjacency is transported by `fm`. -/
theorem rtg_map (hξ : VertexExh ξ) (P : Set ℤ) {a b : ℤ} (ha : a ∈ faceTimes ξ)
    (h : Relation.ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) a b) :
    Relation.ReflTransGen (fun x y => FaceAdjPlane η (I.tm '' P) x y ∨
      FaceAdjPlane η (I.tm '' P) y x) (F.fm a) (F.fm b) := by
  have key : b ∈ faceTimes ξ ∧ Relation.ReflTransGen (fun x y => FaceAdjPlane η (I.tm '' P) x y ∨
      FaceAdjPlane η (I.tm '' P) y x) (F.fm a) (F.fm b) := by
    induction h with
    | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
    | tail hab hbc ih =>
      rename_i b c
      have hc : c ∈ faceTimes ξ := by
        rcases hbc with h | h
        · exact (adj_mem h).2
        · exact (adj_mem h).1
      exact ⟨hc, ih.2.tail ((F.rel_iff hξ P ih.1 hc).1 hbc)⟩
  exact key.2

/-- Reachability by dual adjacency in `η` pulls back along `fm`. -/
theorem rtg_pull (hξ : VertexExh ξ) (P : Set ℤ) {a : ℤ} (ha : a ∈ faceTimes ξ) {k : ℤ}
    (h : Relation.ReflTransGen (fun x y => FaceAdjPlane η (I.tm '' P) x y ∨
      FaceAdjPlane η (I.tm '' P) y x) (F.fm a) k) :
    ∃ j, F.fm j = k ∧
      Relation.ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) a j := by
  have key : ∃ j, j ∈ faceTimes ξ ∧ F.fm j = k ∧
      Relation.ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) a j := by
    induction h with
    | refl => exact ⟨a, ha, rfl, Relation.ReflTransGen.refl⟩
    | tail hab hbc ih =>
      rename_i b c
      obtain ⟨jb, hjb, rfl, hr⟩ := ih
      have hc : c ∈ faceTimes η := by
        rcases hbc with h | h
        · exact (adj_mem h).2
        · exact (adj_mem h).1
      obtain ⟨jc, hjc, rfl⟩ := F.fm_bij.surjOn hc
      exact ⟨jc, hjc, rfl, hr.tail ((F.rel_iff hξ P hjb hjc).2 hbc)⟩
  obtain ⟨j, -, h1, h2⟩ := key
  exact ⟨j, h1, h2⟩

/-- **Left faces of `ξ` map to right faces of `η`.** -/
theorem leftFaces (hξ : VertexExh ξ) (P : Set ℤ) :
    F.fm '' LeftFacesPlane ξ P = RightFacesPlane η (I.tm '' P) := by
  ext k
  constructor
  · rintro ⟨j, ⟨t, ht, j0, hl, hr⟩, rfl⟩
    exact ⟨I.tm t, ⟨t, ht, rfl⟩, F.fm j0, F.faceLeft t j0 hl,
      F.rtg_map hξ P (mem_faceTimes_left hl) hr⟩
  · rintro ⟨s, ⟨t, ht, rfl⟩, k0, hk0, hr⟩
    obtain ⟨j0, hj0⟩ := faceLeftOf_exists hξ t
    have e := F.faceLeft t j0 hj0
    rw [hk0] at e
    obtain rfl : k0 = F.fm j0 := Option.some.inj e
    obtain ⟨j, rfl, hj⟩ := F.rtg_pull hξ P (mem_faceTimes_left hj0) hr
    exact ⟨j, ⟨t, ht, j0, hj0, hj⟩, rfl⟩

/-- **Right faces of `ξ` map to left faces of `η`.** -/
theorem rightFaces (hξ : VertexExh ξ) (P : Set ℤ) :
    F.fm '' RightFacesPlane ξ P = LeftFacesPlane η (I.tm '' P) := by
  ext k
  constructor
  · rintro ⟨j, ⟨t, ht, j0, hl, hr⟩, rfl⟩
    exact ⟨I.tm t, ⟨t, ht, rfl⟩, F.fm j0, F.faceRight t j0 hl,
      F.rtg_map hξ P (mem_faceTimes_right hl) hr⟩
  · rintro ⟨s, ⟨t, ht, rfl⟩, k0, hk0, hr⟩
    obtain ⟨j0, hj0⟩ := faceRightOf_exists hξ t
    have e := F.faceRight t j0 hj0
    rw [hk0] at e
    obtain rfl : k0 = F.fm j0 := Option.some.inj e
    obtain ⟨j, rfl, hj⟩ := F.rtg_pull hξ P (mem_faceTimes_right hj0) hr
    exact ⟨j, ⟨t, ht, j0, hj0, hj⟩, rfl⟩

end MirrorFaceMap

end BipolarBusemann

end
