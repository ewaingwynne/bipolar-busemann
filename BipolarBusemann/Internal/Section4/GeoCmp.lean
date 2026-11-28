module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoD
public import BipolarBusemann.Internal.Section4.GeoPast
public import BipolarBusemann.Internal.Transport.MirrorVtxBeta

/-!
# GEO-D, part 5: the face comparison `GeoCmp` and the unconditional `geo_past`

For `m` with `[m, false] = [0, true]` (that is, `λ_m^- = λ_0^+`) the faces to the right of
`GeoP η m = ι(β^L) ∪ ι(β)` lie in the faces to the right of `pathTimes η 0`, that is have time `≤ 0`.
The proof is a closure induction.  Seeds: the right faces of edges of the rightmost in-path have time
`≤ 0` (`rightIn_faces_le`, `ring_bottom`).  Crossing an edge off `GeoP` from a face of time `≤ 0`
stays in time `≤ 0` unless the edge is on `pathTimes η 0`; such an edge is on `β_0^L ∪ {λ_0}` (the
rest is on `GeoP`), and `left_in_cmp` puts its right face in the left faces of `GeoP`, which are
disjoint from the right faces by the Jordan fact.
-/

@[expose] public section

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

variable {ξ η : ℤ → Step}

/-- Every vertex `[j, false]` of the mirror has a rightmost incoming edge. -/
theorem rightIn_exists_of_mirror (hO : OscZ ξ) (I : MirrorPlaneIso ξ η) :
    ∀ j : ℤ, ∃ r, rightInPlane η j false = some r := by
  intro j
  obtain ⟨j0, rfl⟩ := I.tm.surjective j
  obtain ⟨t, ht⟩ := bdy_B4 ξ hO j0 1
  have h : leftInPlane ξ j0 false = some t := ht
  have := I.leftIn j0 false
  rw [h] at this
  exact ⟨I.tm t, this.symm⟩

section Cmp

variable (hO : OscZ η) (hV : VertexExh η) (hA : PAcyclic η) (m : ℤ)
  (hexR : ∀ j : ℤ, ∃ r, rightInPlane η j false = some r)

include hO hV hA hexR in
theorem geoCmp_of_jordan (h213 : Sub213 η 0)
    (hglue : (Quot.mk (Glue η) (m, false) : Vtx η) = Quot.mk (Glue η) (0, true))
    (hJ : Disjoint (LeftFacesPlane η (GeoP η m)) (RightFacesPlane η (GeoP η m))) :
    GeoCmp η m := by
  have hg : Glue η (m, false) (0, true) := (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 hglue
  -- the rightmost path from `[m, false]` is `β_0^R`
  have hB : ∀ t, t ∈ betaRVSet η m ↔ ∃ k : ℕ+, betaR η 0 k = some t := by
    intro t
    simp only [betaRVSet, betaR, Set.mem_ofPred_eq]
    simp only [rightPathPlane_glue η _ hg]
  have hBP : ∀ t, (∃ k : ℕ+, betaR η 0 k = some t) → t ∈ GeoP η m :=
    fun t ht => Or.inr ((hB t).2 ht)
  -- time dictionary data
  have hfaces := faces_of_exh hO
  have hstr : ∀ t jL jR, faceLeftOf η t = some jL → faceRightOf η t = some jR →
      (jR ≤ 0 ∧ 0 < jL ↔ t ∈ pathTimes η 0) := fun t jL jR hL hR => straddle_iff hO 0 t jL jR hL hR
  have hRF0 : ∀ f, f ∈ RightFacesPlane η (pathTimes η 0) ↔ f ≤ 0 ∧ η f ≠ Step.east := by
    intro f
    rw [h213.2.1]; rfl
  -- the base bound: `faceRightOf` of the rightmost outgoing edge at `[m, false]` is `≤ 0`
  obtain ⟨c, hc⟩ := rightOutPlane_isSome hO hV m false
  have hc' : rightOutPlane η 0 true = some c := by rw [← hc]; exact (rightOutPlane_glue η hg).symm
  have hcB : ∃ k : ℕ+, betaR η 0 k = some c := ⟨1, hc'⟩
  have hcP : c ∈ pathTimes η 0 := Or.inr (Or.inr hcB)
  obtain ⟨jLc, jRc, hLc, hRc⟩ := hfaces c
  have hcbound : jRc ≤ 0 := ((hstr c jLc jRc hLc hRc).2 hcP).1
  -- seeds
  have hseed : ∀ t ∈ GeoP η m, ∃ g, faceRightOf η t = some g ∧ g ≤ 0 := by
    intro t ht
    rcases ht with ⟨k, hk⟩ | hBt
    · exact rightIn_faces_le hO hV ((k : ℕ) - 1) (m, false) 0 ⟨c, jRc, hc, hRc, hcbound⟩ t hk
    · obtain ⟨jL, jR, hL, hR⟩ := hfaces t
      have hp : t ∈ pathTimes η 0 := Or.inr (Or.inr ((hB t).1 hBt))
      exact ⟨jR, hR, ((hstr t jL jR hL hR).2 hp).1⟩
  have hne : ∀ t j, faceRightOf η t = some j → η j ≠ Step.east := by
    intro t j hj
    obtain ⟨jL, jR, hL, hR⟩ := hfaces t
    rw [hR] at hj
    obtain rfl := Option.some.inj hj
    exact (time_dictionary hL hR).2.2.2
  have hneL : ∀ t j, faceLeftOf η t = some j → η j ≠ Step.east := by
    intro t j hj
    obtain ⟨jL, jR, hL, hR⟩ := hfaces t
    rw [hL] at hj
    obtain rfl := Option.some.inj hj
    exact (time_dictionary hL hR).2.2.1
  -- the closure induction
  have key : ∀ f, f ∈ RightFacesPlane η (GeoP η m) → f ≤ 0 ∧ η f ≠ Step.east := by
    rintro f ⟨t, ht, j0, hj0, hrt⟩
    obtain ⟨g0, hg0, hg0le⟩ := hseed t ht
    have e0 : j0 = g0 := by rw [hj0] at hg0; exact Option.some.inj hg0
    subst e0
    have hinv : ∀ f, ReflTransGen (fun x y => FaceAdjPlane η (GeoP η m) x y ∨
        FaceAdjPlane η (GeoP η m) y x) j0 f →
        f ∈ RightFacesPlane η (GeoP η m) ∧ f ≤ 0 ∧ η f ≠ Step.east := by
      intro f hf
      induction hf with
      | refl => exact ⟨⟨t, ht, j0, hj0, ReflTransGen.refl⟩, hg0le, hne t _ hj0⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hbF, hble, hbne⟩ := ih
        rcases hbc with ⟨e, heP, hL, hR⟩ | ⟨e, heP, hL, hR⟩
        · -- `b = left face of e`, `c = right face of e`
          have hcF : c ∈ RightFacesPlane η (GeoP η m) :=
            ((rightFaces_closed η (GeoP η m)) e heP b c hL hR).1 hbF
          obtain ⟨hd1, hd2, -, -⟩ := time_dictionary hL hR
          exact ⟨hcF, by omega, hne e c hR⟩
        · -- `c = left face of e`, `b = right face of e`
          have hcF : c ∈ RightFacesPlane η (GeoP η m) :=
            ((rightFaces_closed η (GeoP η m)) e heP c b hL hR).2 hbF
          obtain ⟨hd1, hd2, -, -⟩ := time_dictionary hL hR
          refine ⟨hcF, ?_, hneL e c hL⟩
          by_contra hcpos
          push Not at hcpos
          have hep : e ∈ pathTimes η 0 := (hstr e c b hL hR).1 ⟨hble, hcpos⟩
          rw [pathTimes_eq_union] at hep
          rcases hep with (hep | hep) | hep
          · have hD := left_in_cmp hO hV hA m hexR hglue (t := e) (Or.inr hep)
            rcases hD with heP' | ⟨f', hf', hf'F⟩
            · exact heP heP'
            · rw [hR] at hf'
              obtain rfl := Option.some.inj hf'
              exact Set.disjoint_left.mp hJ hf'F hbF
          · have hD := left_in_cmp hO hV hA m hexR hglue (t := e) (Or.inl (Set.mem_singleton_iff.mp hep))
            rcases hD with heP' | ⟨f', hf', hf'F⟩
            · exact heP heP'
            · rw [hR] at hf'
              obtain rfl := Option.some.inj hf'
              exact Set.disjoint_left.mp hJ hf'F hbF
          · exact heP (hBP e hep)
    exact (hinv f hrt).2
  intro f hf
  rw [hRF0]
  exact key f hf

end Cmp

end BipolarBusemann

end
