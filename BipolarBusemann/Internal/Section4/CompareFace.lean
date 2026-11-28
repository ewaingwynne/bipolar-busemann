module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CompareBase
public import BipolarBusemann.Internal.Section4.Lemma413Side
public import BipolarBusemann.Internal.Section4.HalfPlaneFace
public import BipolarBusemann.Internal.Section4.HatPrimeFace

/-!
# Comparison of `M_{0,∞}` and `M̂_{n,∞}` (packet C3a), part 4: the faces of `M̂_{n,∞}` are faces of `M_{0,∞}`

* `faceSide_hat_to_prime`: a face on a side of `λ̂_i` in `M(ẑ)` is, through the canonical dictionary of BR2+
  (`λ̂_i ↦ λ_{jdict ζ' i}`), the face on the same side of `λ_{jdict ζ' i}` in `M_{n,∞}`.  The faces are
  recorded at their creation (`faceSide_origin`, `faceSide_newFace`), and the dictionary `DictB` maps recorded
  faces to recorded faces.
* `faceSide_prime_to_half0`: a face of `M_{n,∞}` on a side of `λ_k` is the face of `M_{0,∞}` on the same side
  of `λ_{n+k}` (BH1: `side_dict`).
* `faceSide_hat_to_half0`: the combination, in terms of `hatEdgeId`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

variable {ξ : ℤ → Step} {n : ℕ}

theorem faceSide_hat_to_prime (hc : CmpCtx ξ n) {i F : ℕ} {σ : Bool}
    (h : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) σ = some F) :
    ∃ j, F = lamId (Zhat (shiftSeq ξ (n : ℤ))) j ∧
      faceSideHalf (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i)) σ =
        some (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) j)) := by
  obtain ⟨t, x, y, hz, hF, hmem⟩ := faceSide_origin _ h
  refine ⟨t + 1, hF, ?_⟩
  obtain ⟨k, ι, ν, hd, hC, hM, hN⟩ := canon_at hc.hL hc.hR (max i (t + 1)) 0
  have hi : i ≤ nS (shiftSeq ξ (n : ℤ)) k := (le_max_left _ _).trans hM
  have ht : t + 1 ≤ nS (shiftSeq ξ (n : ℤ)) k := (le_max_right _ _).trans hM
  have hrl : newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y ∈
      (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) k)).faces :=
    (stage_faces_prefix _ ht).subset (newFace_mem hz)
  have hmap := hd.faces _ hrl
  obtain ⟨t', x', y', -, hz', heq⟩ := face_origin _ k _ hmap
  have hhead := newFace_head hz
  have hhead' := newFace_head hz'
  rw [← heq] at hhead'
  simp only [List.head?_map, hhead, Option.map_some] at hhead'
  have hι : ι (lamId (Zhat (shiftSeq ξ (n : ℤ))) (t + 1)) =
      lamId (shiftSeq ξ (n : ℤ)) (t' + 1) := Option.some.inj hhead'
  rw [hC (t + 1) ht] at hι
  have hside := faceSide_newFace (shiftSeq ξ (n : ℤ)) hz' (e := ι (lamId (Zhat (shiftSeq ξ (n : ℤ))) i))
    (right := σ) (by
      rw [← heq]
      cases σ
      · simp only [Bool.false_eq_true, ite_false] at hmem ⊢
        exact List.mem_map.mpr ⟨_, hmem, rfl⟩
      · simp only [ite_true] at hmem ⊢
        exact List.mem_map.mpr ⟨_, hmem, rfl⟩)
  rw [hC i hi, ← hι] at hside
  exact hside

theorem faceSide_prime_to_half0 {k k' : ℕ} {σ : Bool}
    (h : faceSideHalf (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) k) σ =
      some (lamId (shiftSeq ξ (n : ℤ)) k')) :
    faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + k)) σ = some (lamId (shiftSeq ξ 0) (n + k')) := by
  obtain ⟨J, hnJ, hJ, hk'⟩ := (side_dict ξ (n : ℤ) k σ).1 h
  have hk'' := KState.lamId_inj _ hk'
  have hn0 : (0 : ℤ) < J := lt_of_le_of_lt (by positivity) hnJ
  refine (side_dict ξ 0 (n + k) σ).2 ⟨J, hn0, ?_, ?_⟩
  · rw [zero_add]
    push_cast
    exact hJ
  · congr 1
    omega

/-- **The faces of `M̂_{n,∞}` are faces of `M_{0,∞}`.** -/
theorem faceSide_hat_to_half0 (hc : CmpCtx ξ n) {i : ℕ} {σ : Bool} {F : ℕ}
    (h : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) σ = some F) :
    faceSideHalf (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) σ =
      some (hatEdgeId ξ n F) := by
  obtain ⟨j, rfl, h1⟩ := faceSide_hat_to_prime hc h
  rw [hatEdgeId_lam, hatEdgeId_lam]
  exact faceSide_prime_to_half0 h1

end BipolarBusemann.Internal.Section4

end
