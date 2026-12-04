module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetSetBeta

/-!
# `BallDet` set identifications, part 9: `M̂'` faces and the dictionary at `β_n` (packet BD-S)

Setting of `CompareBase`: `ζ' = shiftSeq ξ n`, `ẑ = Zhat ζ'`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`, `CmpCtx ξ n`.

* `PrimeFace ξ n f`: the face `f` of `M_{0,∞}` is the shift of a face on the left of `β_n` in `M_{n,∞}`
  (a face of `M̂'_{n,∞}`).
* `faceSide_half0_to_prime_of_new`: a face of `M_{0,∞}` on a side of `λ_{n+j}` created at time `≥ n` is the shift of
  the face of `M_{n,∞}` on the same side of `λ_j`.
* `beta_edge_hat`: an edge of `β_n` is `λ_{jdict i'}` for an edge `λ̂_{i'}` of `M(ẑ)` which has no left face.
* `S1c_edge_cases`: an `S_1` edge `e` of `M_{n,∞}` with left face `x`: `e ∈ β_n` or `x` is on the right of `β_n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Relation MeasureTheory BipolarBusemann.Internal.Quadrant

/-- The face `f` of `M_{0,∞}` is a face of `M̂'_{n,∞}`: the shift of a face on the left of `β_n`. -/
def PrimeFace (ξ : ℤ → Step) (n : ℕ) (f : ℕ) : Prop :=
  ∃ J, lamId (shiftSeq ξ (n : ℤ)) J ∈ LeftFacesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) ∧
    f = lamId (shiftSeq ξ 0) (n + J)

variable {ξ : ℤ → Step} {n : ℕ}

theorem faceSide_half0_to_prime_of_new {j F : ℕ} {σ : Bool}
    (h : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + j)) σ = some F)
    (hF : ¬ OldFace (shiftSeq ξ 0) n F) :
    ∃ J, F = lamId (shiftSeq ξ 0) (n + J) ∧
      faceSideHalf (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) j) σ =
        some (lamId (shiftSeq ξ (n : ℤ)) J) := by
  obtain ⟨t, x, y, hz, hFt, -⟩ := faceSide_origin _ h
  have ht : n ≤ t := by
    by_contra hlt
    exact hF ⟨t, not_le.mp hlt, x, y, hz, hFt⟩
  obtain ⟨J, hJ0, hJ, hFJ⟩ := (side_dict ξ 0 (n + j) σ).1 h
  have hJt : (J - 0).toNat = t + 1 := KState.lamId_inj _ (hFJ.symm.trans hFt)
  refine ⟨(J - n).toNat, ?_, ?_⟩
  · rw [hFJ]
    congr 1
    omega
  · refine (side_dict ξ (n : ℤ) j σ).2 ⟨J, by omega, ?_, rfl⟩
    rw [← hJ]
    congr 1
    push_cast
    ring

theorem prime_face_id {f : ℕ} (hf : PrimeFace ξ n f) :
    ∃ J, 1 ≤ J ∧ f = lamId (shiftSeq ξ 0) (n + J) ∧ lamId (shiftSeq ξ (n : ℤ)) J ∈
      LeftFacesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) := by
  obtain ⟨J, hJ, rfl⟩ := hf
  obtain ⟨e, s, hs⟩ := leftFaces_side hJ
  obtain ⟨t, x, y, hz, hF, -⟩ := faceSide_origin _ hs
  have := KState.lamId_inj _ hF
  exact ⟨J, by omega, rfl, hJ⟩

variable (hc : CmpCtx ξ n)

include hc in
theorem hB_of_cmp : ∀ i : ℕ, lamId (shiftSeq ξ (n : ℤ)) i ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)) ↔
    (n : ℤ) + (i : ℤ) ∈ betaVSet ξ (n : ℤ) :=
  lamId_mem_betaEdgesHalf_iff hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩

include hc in
/-- The faces left of `β_n` and right of `β_n` are disjoint. -/
theorem beta_lr_disjoint {f : ℕ}
    (hl : f ∈ LeftFacesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))))
    (hr : f ∈ RightFacesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ)))) : False :=
  beta_left_right_disjoint ξ hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩ (hB_of_cmp hc) hl hr

/-- An `S_1` face of `M_{n,∞}` is a face on the right of `β_n`. -/
theorem F1_mem_rightFaces {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {F : ℕ} (hF : F1 ζ F) : F ∈ RightFacesHalf ζ (betaEdgesHalf ζ) := by
  obtain ⟨t, x, y, ⟨k, h1, h2⟩, hz, rfl⟩ := hF
  have h1' : NRk ζ k ≤ t := by
    by_contra hcon
    have heq : NRk ζ k = t + 1 := by omega
    cases k with
    | zero => rw [NRk_zero] at heq; omega
    | succ k =>
      have := NRk_step_east hL hR k
      rw [heq, Nat.add_sub_cancel, hz] at this
      exact absurd this (by simp)
  exact F1_rightFaces hL hR (NLk ζ k - (t + 1)) k t x y h1' h2 le_rfl hz

include hc in
/-- An edge `λ_i` of `β_n` is `λ_{jdict i'}` for an edge `λ̂_{i'}` of `M(ẑ)` which has no left face. -/
theorem beta_edge_hat {i : ℕ} (hb : lamId (shiftSeq ξ (n : ℤ)) i ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ))) :
    ∃ i', jdict (shiftSeq ξ (n : ℤ)) i' = i ∧
      faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i') false = none := by
  have hs : S1c (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) i) := by
    have : lamId (shiftSeq ξ (n : ℤ)) i ∈ {e | IsActiveEdge (shiftSeq ξ (n : ℤ)) e ∧
        e ∈ SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) false} :=
      ⟨⟨i, rfl⟩, Or.inl hb⟩
    rw [hatEdges_eq_S1c hc.hL hc.hR] at this
    exact this
  obtain ⟨i', hi'⟩ := canon_surj hc.hL hc.hR ⟨i, rfl⟩ hs
  have hji : jdict (shiftSeq ξ (n : ℤ)) i' = i := KState.lamId_inj _ hi'
  refine ⟨i', hji, ?_⟩
  cases h : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i') false with
  | none => rfl
  | some gh =>
    exfalso
    obtain ⟨j, hj, hF1⟩ := F1_of_hat_face hc h
    obtain ⟨j', hj', hl⟩ := faceSide_hat_to_prime hc h
    have hjj : j = j' := KState.lamId_inj _ (hj.symm.trans hj')
    subst hjj
    rw [hji] at hl
    have hleft : lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) j) ∈
        LeftFacesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) := ⟨_, hb, _, hl, ReflTransGen.refl⟩
    exact beta_lr_disjoint hc hleft (F1_mem_rightFaces hc.hL hc.hR hF1)

include hc in
/-- An `S_1` edge of `M_{n,∞}` is on `β_n`, or its left face is on the right of `β_n`. -/
theorem S1c_edge_cases {i i' : ℕ} (hi' : jdict (shiftSeq ξ (n : ℤ)) i' = i) {x : ℕ}
    (hx : faceSideHalf (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) i) false = some x) :
    lamId (shiftSeq ξ (n : ℤ)) i ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)) ∨
      x ∈ RightFacesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) := by
  by_cases hβ : lamId (shiftSeq ξ (n : ℤ)) i ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ))
  · exact Or.inl hβ
  · right
    have hs : S1c (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) i) := by
      have := canon_lam_S1c hc.hL hc.hR i'
      rwa [hi'] at this
    have hmem : lamId (shiftSeq ξ (n : ℤ)) i ∈ {e | IsActiveEdge (shiftSeq ξ (n : ℤ)) e ∧
        e ∈ SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) false} := by
      rw [hatEdges_eq_S1c hc.hL hc.hR]; exact hs
    obtain ⟨-, h2⟩ := hmem
    rcases mem_sideEdgesHalf_false.1 h2 with h | ⟨h, hR, hh | hh⟩
    · exact absurd h hβ
    · rw [hx] at hh; rw [Option.some.inj hh]; exact hR
    · exact rightFaces_cross hβ true hh (by simpa using hx) hR

end BipolarBusemann.Internal.Section4

end
