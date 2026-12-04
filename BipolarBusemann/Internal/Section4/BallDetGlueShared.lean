module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueStar
public import BipolarBusemann.Internal.Section4.RigidHdetSetRightAe
public import BipolarBusemann.Internal.Section4.Lemma45BallHat
public import BipolarBusemann.Internal.Boundary.TDStage

/-!
# `BallDet`, clause 3: the old edges of the piece (packet BALLDET-F)

Setting of `CompareBase`: `ẑ = Zhat (shiftSeq ξ n)`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`, `T = stageN ζ₀ n`,
`q` an infinite geodesic of `M(ẑ)` from the source, `D = ι '' (closed right side of q)`.

* `ur_to_ul`: a stub that has left the upper-right list was put on the upper-left list (activated).
* `lam0_mem_side_false`: the first edge of `M(ẑ)` is in the closed right side of `q`.
* `shared_iff`: **the old edges of `D` are the old active edge and the stubs of `T`** (the hypothesis `hSh` of
  `restrPartIso_glue_chain`), for a walk whose second coordinate is unbounded below.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

theorem ur_to_ul (ζ : ℕ → Step) {n e : ℕ} (he : e ∈ (stageN ζ n).UR) :
    ∀ m, n ≤ m → e ∉ (stageN ζ m).UR → ∃ t1, n ≤ t1 ∧ e ∈ (stageN ζ t1).UL := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro h; exact absurd he h
  | succ m hm ih =>
    intro h
    by_cases hmU : e ∈ (stageN ζ m).UR
    · refine ⟨m + 1, by omega, ?_⟩
      rw [stageN_succ413] at h ⊢
      rcases hz : ζ m with _ | ⟨x, y⟩
      · rw [hz] at h
        have hstep : (stageN ζ m).step Step.east = (stageN ζ m).stepEast := rfl
        rw [hstep] at h ⊢
        cases hUR : (stageN ζ m).UR with
        | nil => rw [hUR] at hmU; simp at hmU
        | cons e0 UR' =>
          obtain ⟨-, hUL, hUR', -⟩ := stepEast_cons_fields _ e0 UR' hUR
          rw [hUR'] at h
          rw [hUR] at hmU
          rcases List.mem_cons.mp hmU with h1 | h1
          · rw [hUL, h1]; simp
          · exact absurd h1 h
      · exfalso
        rw [hz] at h
        have hstep : (stageN ζ m).step (Step.face x y) = (stageN ζ m).stepFace x y := rfl
        rw [hstep, stepFace_UR] at h
        exact h (List.mem_append_right _ hmU)
    · exact ih hmU

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hg hq in
theorem lam0_mem_side_false :
    lamId (Zhat (shiftSeq ξ (n : ℤ))) 0 ∈ SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false := by
  by_cases h : lamId (Zhat (shiftSeq ξ (n : ℤ))) 0 ∈ Set.range q
  · exact mem_sideEdgesHalf_false.2 (Or.inl h)
  · obtain ⟨f, hf, hfR⟩ := quad_ext_right_leftFace hg X hq ⟨0, rfl⟩ h (faceSide_true_zero _)
    exact mem_sideEdgesHalf_false.2 (Or.inr ⟨f, hfR, Or.inl hf⟩)

include hc hg hq in
/-- **The old edges of the piece.** -/
theorem shared_iff (hR0 : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) {e : ℕ}
    (he : e < (stageN (shiftSeq ξ 0) n).E.length) :
    e ∈ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false ↔
      e ∈ (stageN (shiftSeq ξ 0) n).active :: (stageN (shiftSeq ξ 0) n).UR := by
  constructor
  · rintro ⟨eh, heh, rfl⟩
    obtain ⟨i, rfl⟩ := sideEdges_active hg hq false eh heh
    rw [hatEdgeId_lam] at he ⊢
    rcases Nat.eq_zero_or_pos (jdict (shiftSeq ξ (n : ℤ)) i) with h0 | hpos
    · rw [h0]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      obtain ⟨m, hm⟩ : ∃ m, n + jdict (shiftSeq ξ (n : ℤ)) i = m + 1 :=
        ⟨n + jdict (shiftSeq ξ (n : ℤ)) i - 1, by omega⟩
      rw [hm] at he ⊢
      have hnm : n ≤ m := by omega
      rcases lamId_succ_cases (shiftSeq ξ 0) m with h | h
      · have := stageN_E_mono (shiftSeq ξ 0) hnm
        omega
      · exact (old_ul_or_ur (shiftSeq ξ 0) n he m hnm).2 h
  · intro hL
    rcases List.mem_cons.1 hL with h | h
    · refine ⟨_, lam0_mem_side_false hg hq, ?_⟩
      rw [hatEdgeId_zero, h]; rfl
    · have hgone := ur_gone hR0 n (le_refl _) h
      obtain ⟨t1, ht1, hUL⟩ := ur_to_ul (shiftSeq ξ 0) h _ (eta_ge hR0 n) hgone
      obtain ⟨i, hi⟩ := stub_hat hc h hUL ht1
      refine ⟨_, ?_, hi⟩
      by_cases hmem : lamId (Zhat (shiftSeq ξ (n : ℤ))) i ∈ Set.range q
      · exact mem_sideEdgesHalf_false.2 (Or.inl hmem)
      · have hrn : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) true =
            none := by
          cases hh : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) true with
          | none => rfl
          | some ĥ =>
            exfalso
            have h2 := faceSide_hat_to_half0 hc hh
            rw [hi] at h2
            obtain ⟨t, x, y, hz, hF, hmem'⟩ := faceSide_origin _ h2
            simp only [ite_true] at hmem'
            have h3 := (newFace_cr hz hmem').2
            have ht : t < n := by
              by_contra hcon
              have := stageN_E_mono (shiftSeq ξ 0) (not_lt.1 hcon)
              omega
            exact hat_face_not_old hh ⟨t, ht, x, y, hz, hF⟩
        obtain ⟨f, hf, hfR⟩ := quad_ext_right_leftFace hg X hq ⟨i, rfl⟩ hmem hrn
        exact mem_sideEdgesHalf_false.2 (Or.inr ⟨f, hfR, Or.inl hf⟩)

end BipolarBusemann.Internal.Section4

end
