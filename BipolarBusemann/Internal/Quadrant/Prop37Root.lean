/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Exh
public import BipolarBusemann.Internal.Quadrant.Prop37Dict

/-!
# Prop 3.7, the root of the side map in the bead (packet G6b; G4)

For a `BeadPiece` `BP` of the side `side`:
* `exists_root`: the first dart `g0` of the geodesic is a dart of the piece with `Qroot side Ml g0` and
  stage dart `2 * p 0`;
* `exists_rot_link`: the rotation of the piece links the boundary dart of the root edge to `g0`:
  (left) `Ml.rot y = g0`, (right) `Ml.rot g0 = edgeInv z`, with the stage darts `2 * UL[0]`, resp.
  `2 * LR[0] + 1`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue BipolarBusemann.FinGeod

variable {ζ : ℕ → Step}

namespace BeadPiece

variable {X : XDPKind} {q side : Bool} {m : ℕ} (BP : BeadPiece ζ X q side m)

theorem exists_root (hg : BeadGood ζ) (hc : IsCut ζ m) :
    ∃ g0 : Fin BP.Nl, Qroot side BP.Ml g0 ∧ (BP.K.e (BP.ι g0)).1 = 2 * BP.p 0 := by
  obtain ⟨side', s, t, h⟩ := exists_cutSetup BP.hb BP.hSS
  obtain ⟨d0, rest, hgd⟩ : ∃ d0 rest, BP.g = d0 :: rest := by
    cases hgl : BP.g with
    | nil => exact absurd hgl h.ne_nil
    | cons d0 rest => exact ⟨d0, rest, rfl⟩
  have hd0 : d0 ∈ BP.g := by rw [hgd]; simp
  have hhead : eid BP.K d0 = BP.p 0 := by
    have := congrArg List.head? BP.hmap
    rw [hgd] at this
    simpa [List.range_succ_eq_map] using this
  have htl : BP.M.tail d0 := BP.hgt d0 hd0
  have hev : dartSide BP.K d0 = false := by
    have := (BP.K.tail d0).mp htl
    rw [KState.presentFwd_iff (BP.K.e d0).2] at this
    unfold dartSide
    simp only [decide_eq_false_iff_not]
    omega
  have hval := dart_val BP.K hhead false hev
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hval
  have hrange : d0 ∈ Set.range BP.ι := by
    rw [BP.hr]; exact (h.seam_mem side hd0).1
  obtain ⟨g0, hg0⟩ := hrange
  refine ⟨g0, ⟨?_, ?_⟩, by rw [hg0]; exact hval⟩
  · rw [BP.hF3, vmap_tail BP.hR, hg0]
    have hs0 : dartTailVertex BP.M d0 = s := h.path.2.1 d0 (by rw [hgd]; simp)
    rw [hs0]; exact h.src
  · have hmem : d0 ∈ BP.g := hd0
    cases side
    · -- right: the dart itself is external
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [BP.hF1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Or.inr (by rw [hg0]; exact hmem)
    · simp only [↓reduceIte]
      rw [BP.hF1]
      simp only [↓reduceIte]
      refine Or.inr ?_
      rw [BP.hR.1, hg0, BP.M.edgeInv_invol]; exact hmem

theorem rot_bdy_left {N : ℕ} {B : DirectedMapWithMissing (Fin N)} (hB : IsBipolar B) {y a : Fin N}
    (hy : bdyDartF true B y) (hQ : Qroot true B a) : B.rot y = a := by
  have hy' : B.IsOuter y ∧ ¬ B.missing y ∧ B.tail y ∧ IsSourceV B (dartTailVertex B y) := by
    simpa [bdyDartF] using hy
  have hφ : B.toCombinatorialMap.faceSucc (B.edgeInv (B.rot y)) = y := by
    change B.rot.symm (B.edgeInv (B.edgeInv (B.rot y))) = y
    rw [B.edgeInv_invol]; simp
  have : Qroot true B (B.rot y) := by
    refine ⟨by rw [vtx_rot']; exact hy'.2.2.2, ?_⟩
    simp only [↓reduceIte]
    rw [← outer_faceSucc_iff, hφ]
    exact hy'.1
  exact Qroot_unique hB true this hQ

theorem rot_bdy_right {N : ℕ} {B : DirectedMapWithMissing (Fin N)} (hB : IsBipolar B) {z a : Fin N}
    (hz : bdyDartF false B z) (hQ : Qroot false B a) : B.rot a = B.edgeInv z := by
  have hz' : B.IsOuter z ∧ ¬ B.missing z ∧ ¬ B.tail z ∧ IsSourceV B (dartHeadVertex B z) := by
    simpa [bdyDartF] using hz
  have : Qroot false B (B.toCombinatorialMap.faceSucc z) := by
    refine ⟨?_, ?_⟩
    · have h1 : B.toCombinatorialMap.faceSucc z = B.rot.symm (B.edgeInv z) := rfl
      have h2 : dartTailVertex B (B.rot (B.rot.symm (B.edgeInv z))) =
          dartTailVertex B (B.rot.symm (B.edgeInv z)) := vtx_rot' B _
      rw [Equiv.apply_symm_apply] at h2
      rw [h1, ← h2]
      exact hz'.2.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [outer_faceSucc_iff]; exact hz'.1
  have h3 := Qroot_unique hB false this hQ
  have h4 : B.rot.symm (B.edgeInv z) = a := h3
  rw [← h4]; simp

/-- Left side: the boundary dart of the root edge and the root are rotation neighbours in the piece. -/
theorem exists_rot_link_left (BP : BeadPiece ζ X q true m) (hg : BeadGood ζ) (hc : IsCut ζ m)
    {g0 : Fin BP.Nl} (hQ : Qroot true BP.Ml g0) :
    ∃ y0 : Fin BP.Nl, BP.Ml.rot y0 = g0 ∧
      (BP.K.e (BP.ι y0)).1 = 2 * (stageN ζ m).UL[0]'(by
        have := UL_length_stageN hg.1 m
        have := hg.1 m
        omega) := by
  have hUL : 0 < (stageN ζ m).UL.length := by
    have := UL_length_stageN hg.1 m
    have := hg.1 m
    omega
  obtain ⟨yl, hyl, hylK, -, -⟩ := left_link hg hc BP.K BP.hb BP.hbl BP.hR
    (by simpa using BP.hF1) (by simpa using BP.hF2) BP.hF3 0 hUL
  exact ⟨yl, rot_bdy_left BP.hbl hyl hQ, hylK⟩

/-- Right side. -/
theorem exists_rot_link_right (BP : BeadPiece ζ X q false m) (hg : BeadGood ζ) (hc : IsCut ζ m)
    {g0 : Fin BP.Nl} (hQ : Qroot false BP.Ml g0) :
    ∃ z0 : Fin BP.Nl, BP.Ml.rot g0 = BP.Ml.edgeInv z0 ∧
      (BP.K.e (BP.ι z0)).1 = 2 * (stageN ζ m).LR[0]'(by
        have := (inv_stageN ζ m).lrne
        exact List.length_pos_iff.mpr this) + 1 := by
  have hUL : 0 < (stageN ζ m).UL.length := by
    have := UL_length_stageN hg.1 m
    have := hg.1 m
    omega
  have hLR : 0 < (stageN ζ m).LR.length := List.length_pos_iff.mpr (inv_stageN ζ m).lrne
  obtain ⟨zr, hzr, hzrK, -, -⟩ := right_link hg (R_unbounded_of_cutTimes hg.2) hc BP.K BP.hb BP.hbl
    BP.hR (by simpa using BP.hF1) (by simpa using BP.hF2) BP.hF3 hUL 0 hLR
  exact ⟨zr, rot_bdy_right BP.hbl hzr hQ, hzrK⟩

end BeadPiece

end BipolarBusemann.Internal.Quadrant

end
