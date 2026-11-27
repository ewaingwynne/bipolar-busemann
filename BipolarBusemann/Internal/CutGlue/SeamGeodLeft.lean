/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamGeodSide
public import BipolarBusemann.Frozen.Geodesic.IsLeftmostGeodesic

/-!
# The seam is the leftmost geodesic of the glue (packet CG8, part 5)

For `A` of class `ML` and `B` of class `MR` glued along the seam `C : SeamCfg A B`:

* `SeamCfg.no_interior_dart`: a geodesic of the glue contains no dart of `A` which is not a seam
  dart (otherwise its restriction would give a second geodesic of `A`);
* `SeamCfg.isLeftmostGeodesic_seamG` (**CG8**): the seam is the leftmost XDP geodesic of the glue.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Quiver

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B) {N : ℕ} (e : C.Dart ≃ Fin N) {X : XDPKind}

/-- A geodesic of the glue contains no dart of `A` which is not a seam dart. -/
theorem no_interior_dart (hA : IsBipolar A) (hB : IsBipolar B) (hML : IsMLRep X A)
    (hMR : IsMRRep X B) {Q : List (Fin N)} (hQ : IsXDPGeodesic (relabelG e C.glueMap) X Q)
    {a : Fin NA} (haQ : e (C.iA a) ∈ Q) : C.hasA (C.gA a) := by
  have hBG : IsBipolar (relabelG e C.glueMap) := C.isBipolar_glueFin e
  have hs := C.isSourceV_seam e
  have ht := C.isSinkV_seam e
  have hgeo := C.isXDPGeodesic_seamG e X hA hB hML hMR
  have hML' := hML
  obtain ⟨P, hP, hPu, hmem⟩ := hML'
  obtain ⟨Q1, Q2, rfl⟩ := List.append_of_mem haQ
  have hlen := isXDPGeodesic_length_eq hBG hQ hgeo
  rw [C.length_seamG] at hlen
  obtain ⟨u, h1, h2⟩ := geod_split hBG hs ht (A := Q1) (C := e (C.iA a) :: Q2) hQ
  obtain ⟨v, h3, h4⟩ := geod_split hBG hs ht (A := Q1 ++ [e (C.iA a)]) (C := Q2)
    (by simpa using hQ)
  have hu : dartTailVertex (relabelG e C.glueMap) (e (C.iA a)) = u :=
    h2.1.2.1 _ (by simp)
  have hv : dartHeadVertex (relabelG e C.glueMap) (e (C.iA a)) = v :=
    h3.1.2.2.1 _ (by simp)
  have hta : A.tail a := by
    have := (h3.1.1.1 (e (C.iA a)) (by simp)).2
    have h' : C.glueMap.tail (C.iA a) := by simpa [relabelG] using this
    exact (C.tailD_iA a).mp h'
  obtain ⟨p0, hp0, hl0⟩ := ext_of_dartGeodesic h1
  obtain ⟨p0', hp0', hl0'⟩ := ext_of_dartGeodesic h4
  rw [C.tail_eiA] at hu
  rw [C.head_eiA] at hv
  subst hu hv
  have hlen' : p0.length + 1 + p0'.length = C.h := by
    rw [hl0, hl0']; simp at hlen; omega
  let edge : dartTailVertex A a ⟶ dartHeadVertex A a := ⟨⟨a, C.nmA a, hta⟩, rfl, rfl⟩
  obtain ⟨p1, p2, hp12⟩ := (C.glueAbs e X hA hB hML hMR).through_edge edge p0 p0' hp0 hp0' hlen'
  obtain ⟨L1, hL1, hl1⟩ := exists_dartPath_of_path p1
  obtain ⟨L2, hL2, hl2⟩ := exists_dartPath_of_path p2
  have hL2 : IsDartPathFromTo A (dartHeadVertex A a) (C.vA C.h) L2 := hL2
  have hp12' : p1.length + 1 + p2.length = C.h := hp12
  have hpath : IsDartPathFromTo A (C.vA 0) (C.vA C.h) (L1 ++ a :: L2) := by
    have hsingle := isDartPathFromTo_single (M := A) a (C.nmA a) hta
    have h12 : IsDartPathFromTo A (dartTailVertex A a) (C.vA C.h) (a :: L2) := by
      have := (isDartPathFromTo_append_iff _ _ [a] L2).mpr ⟨_, hsingle, hL2⟩
      simpa using this
    exact (isDartPathFromTo_append_iff _ _ L1 (a :: L2)).mpr ⟨_, hL1, h12⟩
  have hseam : IsXDPGeodesic A X C.seamA := by
    have := C.seamA_eq hA hP hmem
    rw [this]; exact hP
  have hdart := (isXDPGeodesic_iff_dart hA C.vA_zero_isSource C.vA_h_isSink).mp hseam
  have hLgeo : IsXDPGeodesic A X (L1 ++ a :: L2) := by
    refine (isXDPGeodesic_iff_dart hA C.vA_zero_isSource C.vA_h_isSink).mpr ⟨hpath, ?_⟩
    rw [hdart.2]
    have : (L1 ++ a :: L2).length = C.seamA.length := by
      simp [seamA]; omega
    rw [this]
  have hLP := hPu _ hLgeo
  have haP : a ∈ P := by rw [← hLP]; simp
  have := (hmem (A.edgeInv a)).mpr (by rw [A.edgeInv_invol]; exact haP)
  obtain ⟨k, hk, hk'⟩ := C.mem_lrDarts_iff.mp this
  exact ⟨k, hk, by rw [← hk']⟩

/-- **CG8, leftmost.** The seam is the leftmost XDP geodesic of the glue. -/
theorem isLeftmostGeodesic_seamG (hA : IsBipolar A) (hB : IsBipolar B) (hML : IsMLRep X A)
    (hMR : IsMRRep X B) :
    IsLeftmostGeodesic (relabelG e C.glueMap) X (C.seamG e) := by
  have hBG : IsBipolar (relabelG e C.glueMap) := C.isBipolar_glueFin e
  have hgeo := C.isXDPGeodesic_seamG e X hA hB hML hMR
  refine ⟨hgeo, fun Q hQ d hd => ?_⟩
  obtain ⟨s0, hs0, -⟩ := hBG.exists_source
  obtain ⟨t0, ht0, -⟩ := hBG.exists_sink
  have hSS := geod_isSSPath hBG hs0 ht0 hgeo
  rw [mem_sideDarts_of_colouring hBG hSS (C.isSideColouring_seamG e) false d]
  obtain ⟨x, rfl⟩ := e.surjective d
  rw [relabelG_edgeInv]
  simp only [Equiv.symm_apply_apply]
  rw [C.glueMap_edgeInv]
  rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : C.hasA a
    · left; rw [C.sideD_iA]; simp [ha]
    · by_cases hg : C.hasA (C.gA a)
      · right; rw [C.alphaP_iA, C.sideD_iA]; simp [hg]
      · exact absurd (C.no_interior_dart e hA hB hML hMR hQ hd) hg
  · by_cases hb : C.hasB b
    · obtain ⟨i, hi, rfl⟩ := hb
      right
      rw [C.alphaP_iB, C.sideD_iB]
      simp [C.not_hasB_gB_bU hi]
    · left; rw [C.sideD_iB]; simp [hb]

end SeamCfg

end CutGlue

end BipolarBusemann

end
