module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimePlane
public import BipolarBusemann.Internal.Section4.JordanMain
public import BipolarBusemann.Internal.Section4.ContainPlane
public import BipolarBusemann.Internal.Section4.RigidHdetSetHat

/-!
# `BallDet` set identifications, part 8: the two sides of `β_n` in `M_{n,∞}` are disjoint (packet BD-S)

* `rightFacesHalf_to_plane`: a face of the right side of the half-plane `β_n` is a shifted face of the right side
  of the plane path `β_n^L ∪ β_n`, created after time `n` (mirror of `leftFacesHalf_to_plane`).
* `beta_left_right_disjoint`: `LeftFacesHalf ζ β ∩ RightFacesHalf ζ β = ∅` for `ζ = shiftSeq ξ n`
  (with the plane Jordan fact `jordan_disjoint`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Relation MeasureTheory BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Internal.LocalLimit.Ball

theorem rightFacesHalf_to_plane (ξ : ℤ → Step) {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    {f : ℕ} (hf : f ∈ RightFacesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n))) :
    ∃ j : ℤ, n < j ∧ f = lamId (shiftSeq ξ n) (j - n).toNat ∧
      j ∈ RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) := by
  obtain ⟨e0, he0, f0, hf0, hrel⟩ := hf
  obtain ⟨k0, rfl, hk0⟩ := betaEdgesHalf_lam hO hV hA h213 hG he0
  obtain ⟨j0, hnj0, hj0, rfl⟩ := (side_dict ξ n k0 true).1 hf0
  have hseed : j0 ∈ RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) :=
    rightFace_seed (t := n + k0) (Or.inr hk0) hj0
  clear hf0 hj0
  induction hrel with
  | refl => exact ⟨j0, hnj0, rfl, hseed⟩
  | tail _ hbc ih =>
    rename_i b c
    obtain ⟨jb, hnjb, rfl, hjb⟩ := ih
    have key : ∀ (e : ℕ) (x y : ℕ), e ∉ betaEdgesHalf (shiftSeq ξ n) →
        faceSideHalf (shiftSeq ξ n) e false = some x → faceSideHalf (shiftSeq ξ n) e true = some y →
        ∃ k, e = lamId (shiftSeq ξ n) k ∧ n + (k : ℤ) ∉ betaLSet ξ n ∪ betaVSet ξ n ∧
          ∃ jx jy : ℤ, n < jx ∧ n < jy ∧ faceLeftOf ξ (n + k) = some jx ∧
            faceRightOf ξ (n + k) = some jy ∧ x = lamId (shiftSeq ξ n) (jx - n).toNat ∧
            y = lamId (shiftSeq ξ n) (jy - n).toNat := by
      intro e x y he hx hy
      obtain ⟨k, rfl⟩ := active_of_faceSides _ hx hy
      refine ⟨k, rfl, ?_, ?_⟩
      · rintro (h | h)
        · have := betaLSet_lt h213 h
          omega
        · exact he ((hB k).2 h)
      · obtain ⟨jx, h1, h2, h3⟩ := (side_dict ξ n k false).1 hx
        obtain ⟨jy, h4, h5, h6⟩ := (side_dict ξ n k true).1 hy
        exact ⟨jx, jy, h1, h4, h2, h5, h3, h6⟩
    rcases hbc with ⟨e, he, hx, hy⟩ | ⟨e, he, hx, hy⟩
    · obtain ⟨k, rfl, hk, jx, jy, h1, h4, h2, h5, h3, h6⟩ := key e _ _ he hx hy
      have hjx : jx = jb := lamId_toNat_inj _ h1 hnjb h3.symm
      subst hjx
      exact ⟨jy, h4, h6, (rightFaces_adj hk h2 h5).1 hjb⟩
    · obtain ⟨k, rfl, hk, jx, jy, h1, h4, h2, h5, h3, h6⟩ := key e _ _ he hx hy
      have hjy : jy = jb := lamId_toNat_inj _ h4 hnjb h6.symm
      subst hjy
      exact ⟨jx, h1, h3, (rightFaces_adj hk h2 h5).2 hjb⟩

/-- **The two sides of `β_n` in `M_{n,∞}` are disjoint** (from the plane Jordan fact). -/
theorem beta_left_right_disjoint (ξ : ℤ → Step) {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    {f : ℕ} (hl : f ∈ LeftFacesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)))
    (hr : f ∈ RightFacesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n))) : False := by
  obtain ⟨j, hnj, rfl, hjL⟩ := leftFacesHalf_to_plane ξ hO hV hA h213 hG hB hl
  obtain ⟨j', hnj', hjj, hjR⟩ := rightFacesHalf_to_plane ξ hO hV hA h213 hG hB hr
  have := lamId_toNat_inj _ hnj hnj' hjj
  subst this
  exact Set.disjoint_left.mp (jordan_disjoint hO hV hA n h213) hjL hjR

end BipolarBusemann.Internal.Section4

end
