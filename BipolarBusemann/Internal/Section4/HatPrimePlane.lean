module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeFace
public import BipolarBusemann.Internal.Section4.JordanMain
public import BipolarBusemann.Internal.Section4.Lemma42Edge
public import BipolarBusemann.Internal.Boundary.SubmapFaces

/-!
# `bh_hatMap'`, part 2: the left side of `β_n^L ∪ β_n` in the plane, and the edge dictionary (packet BH4)

All faces of the plane lie on a side of `P' = β_n^L ∪ β_n` in the following sense, proved by the usual induction
on the face index (`λ_{j-1}` has left face `j`, and its right face is older):

* `rightFaces_ge`: every face `j ≤ n` is on the right of `P'`.  The induction goes upward; the only edge
  straddling `n` that is not on `P'` is `λ_n`, which is an edge of `M̂_{n,∞}` (`lemma42_edges`).
* `leftFaces_gt`: every face on the left of `P'` is created after time `n` (Jordan fact `jordan_disjoint`).
* `leftFacesHalf_of_plane`: every plane left face of `P'` is, shifted, in `LeftFacesHalf ζ (betaEdgesHalf ζ)`.
  The induction goes downward along the left faces of the edges `λ_{j-1}`, `j - 1 ≥ n`, which are never edges
  of `β_n^L`, until an edge of `β_n` is met.
* `lam_mem_side_true_iff`: the **edge dictionary** `λ_k ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) true ↔
  n + k ∈ hatEdges' ξ n`, for active edges.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory Relation BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Internal.LocalLimit.Ball

/-- Crossing an edge outside `P` stays in the right faces of `P`. -/
theorem rightFaces_adj {ξ : ℤ → Step} {P : Set ℤ} {t : ℤ} (ht : t ∉ P) {f g : ℤ}
    (hf : faceLeftOf ξ t = some f) (hg : faceRightOf ξ t = some g) :
    f ∈ RightFacesPlane ξ P ↔ g ∈ RightFacesPlane ξ P := by
  have hadj : FaceAdjPlane ξ P f g := ⟨t, ht, hf, hg⟩
  constructor
  · rintro ⟨t0, ht0, j0, hj0, hr⟩
    exact ⟨t0, ht0, j0, hj0, hr.tail (Or.inl hadj)⟩
  · rintro ⟨t0, ht0, j0, hj0, hr⟩
    exact ⟨t0, ht0, j0, hj0, hr.tail (Or.inr hadj)⟩

/-- Every face `j ≤ n` is on the right of `β_n^L ∪ β_n`. -/
theorem rightFaces_ge {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) {n : ℤ}
    (h213 : Sub213 ξ n) {j : ℤ} (hjn : j ≤ n) (hne : ξ j ≠ Step.east) :
    j ∈ RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) := by
  suffices H : ∀ m : ℕ, ∀ j : ℤ, (n - j).toNat = m → j ≤ n → ξ j ≠ Step.east →
      j ∈ RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) from H _ j rfl hjn hne
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hm hn hne
    have hC := faceRightOf_self hne
    by_cases hP : j ∈ betaLSet ξ n ∪ betaVSet ξ n
    · exact ⟨j, hP, j, hC, ReflTransGen.refl⟩
    · obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO j
      rw [hC] at hR
      have hjj := Option.some.inj hR
      subst hjj
      have hTD := time_dictionary hL hC
      by_cases hjL : jL ≤ n
      · have := ih (n - jL).toNat (by omega) jL rfl hjL hTD.2.2.1
        exact (rightFaces_adj hP hL hC).1 this
      · have hstr := (straddle_iff hO n j jL j hL hC).mp ⟨hn, by omega⟩
        rcases hstr with h1 | ⟨k, hk⟩ | ⟨k, hk⟩
        · -- the edge `λ_n`
          have hn1 : j ∈ hatEdges ξ n := by
            rw [h1]
            exact (lemma42_edges hO hV hA n h213).2 ⟨le_rfl, ReflTransGen.refl⟩
          obtain ⟨-, h2 | ⟨j', hj', h3⟩⟩ := hn1
          · exact absurd (Or.inr h2) hP
          · rcases h3 with h3 | h3
            · rw [hL] at h3
              have := Option.some.inj h3
              subst this
              exact (rightFaces_adj hP hL hC).1 hj'
            · rw [hC] at h3
              have := Option.some.inj h3
              subst this
              exact hj'
        · exact absurd (Or.inl ⟨k, hk⟩) hP
        · have := h213.2.2.2.2.2 k j hk
          omega

/-- A face on the left of `β_n^L ∪ β_n` is a face (not an east step) created after time `n`. -/
theorem leftFaces_gt {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) {n : ℤ}
    (h213 : Sub213 ξ n) {j : ℤ} (hj : j ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)) :
    n < j ∧ ξ j ≠ Step.east := by
  have hne : ξ j ≠ Step.east := by
    obtain ⟨t, -, j₀, hj₀, hrt⟩ := hj
    have h0 := (faceLeftOf_gt hj₀).2
    induction hrt with
    | refl => exact h0
    | tail _ hstep ih =>
      rcases hstep with ⟨t', -, hx, hy⟩ | ⟨t', -, hy, hx⟩
      · exact (faceRightOf_le hy).2
      · exact (faceLeftOf_gt hy).2
  refine ⟨?_, hne⟩
  by_contra hcon
  have hR := rightFaces_ge hO hV hA h213 (not_lt.mp hcon) hne
  exact Set.disjoint_left.mp (jordan_disjoint hO hV hA n h213) hj hR

/-- Every plane face on the left of `β_n^L ∪ β_n`, shifted, is on the left of the half-plane `β_n`. -/
theorem leftFacesHalf_of_plane (ξ : ℤ → Step) {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n)
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    {j : ℤ} (hj : j ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)) :
    lamId (shiftSeq ξ n) (j - n).toNat ∈ LeftFacesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) := by
  suffices H : ∀ m : ℕ, ∀ j : ℤ, (j - n).toNat = m →
      j ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) →
      lamId (shiftSeq ξ n) (j - n).toNat ∈
        LeftFacesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) from H _ j rfl hj
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hm hj
    obtain ⟨hnj, hne⟩ := leftFaces_gt hO hV hA h213 hj
    have hC := faceLeftOf_pred hne
    by_cases hP : (j - 1) ∈ betaLSet ξ n ∪ betaVSet ξ n
    · have hP' : (j - 1) ∈ betaVSet ξ n := by
        rcases hP with h | h
        · have := betaLSet_lt h213 h
          omega
        · exact h
      have hk : n + (((j - 1 - n).toNat : ℕ) : ℤ) = j - 1 := by omega
      have hB' := (hB (j - 1 - n).toNat).2 (by rw [hk]; exact hP')
      refine ⟨_, hB', ?_⟩
      refine ⟨lamId (shiftSeq ξ n) (j - n).toNat, ?_, ReflTransGen.refl⟩
      refine (side_dict ξ n (j - 1 - n).toNat false).2 ⟨j, hnj, ?_, rfl⟩
      rw [hk]; exact hC
    · obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO (j - 1)
      rw [hC] at hL
      have hjj := Option.some.inj hL
      subst hjj
      have hTD := time_dictionary hC hR
      have hjR : jR ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) :=
        (leftFaces_adj hP hC hR).1 hj
      obtain ⟨hnR, -⟩ := leftFaces_gt hO hV hA h213 hjR
      have := ih (jR - n).toNat (by omega) jR rfl hjR
      obtain ⟨e0, he0, f0, hf0, hrel⟩ := this
      refine ⟨e0, he0, f0, hf0, hrel.tail (Or.inr ?_)⟩
      have hk : n + (((j - 1 - n).toNat : ℕ) : ℤ) = j - 1 := by omega
      refine ⟨lamId (shiftSeq ξ n) (j - 1 - n).toNat, ?_, ?_, ?_⟩
      · intro hmem
        have := (hB (j - 1 - n).toNat).1 hmem
        rw [hk] at this
        exact hP (Or.inr this)
      · refine (side_dict ξ n (j - 1 - n).toNat false).2 ⟨j, hnj, ?_, rfl⟩
        rw [hk]; exact hC
      · refine (side_dict ξ n (j - 1 - n).toNat true).2 ⟨jR, hnR, ?_, rfl⟩
        rw [hk]; exact hR

/-- **The edge dictionary for the left side.**  For an active edge `λ_k` of `M_{n,∞}`:
`λ_k ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) true ↔ n + k ∈ hatEdges' ξ n`. -/
theorem lam_mem_side_true_iff (ξ : ℤ → Step) {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    (k : ℕ) :
    lamId (shiftSeq ξ n) k ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔
      n + (k : ℤ) ∈ hatEdges' ξ n := by
  constructor
  · exact lam_mem_side_true_imp ξ hO hV hA h213 hG hB
  · rintro (h | h | ⟨-, j, hj, hs⟩)
    · have := betaLSet_lt h213 h
      omega
    · exact Or.inl ((hB k).2 h)
    · obtain ⟨hnj, -⟩ := leftFaces_gt hO hV hA h213 hj
      refine Or.inr ⟨lamId (shiftSeq ξ n) (j - n).toNat, ?_, ?_⟩
      · simp only [ite_true]
        exact leftFacesHalf_of_plane ξ hO hV hA h213 hB hj
      · rcases hs with hs | hs
        · exact Or.inl ((side_dict ξ n k false).2 ⟨j, hnj, hs, rfl⟩)
        · exact Or.inr ((side_dict ξ n k true).2 ⟨j, hnj, hs, rfl⟩)

end BipolarBusemann.Internal.Section4

end
