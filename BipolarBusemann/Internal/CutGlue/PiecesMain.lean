module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.Pieces
public import BipolarBusemann.Frozen.Geodesic.LeftFaces
public import BipolarBusemann.Frozen.Geodesic.RightFaces

/-!
# The cut pieces of a bipolar map (packets CG4 and CG5, statements)

Let `M` be bipolar and `P` a simple source-sink dart path (`IsSSPath`).  The restrictions of `M`
to the closed sides `SideDarts M P true` and `SideDarts M P false` (frozen `IsRestriction` with
`range ι = SideDarts`, and the marked face containing the reversed darts of `P`, resp. the darts of
`P`, exactly the data of the frozen `IsLeftPart`, `IsRightPart`) satisfy:

* existence (`exists_cutLeft`, `exists_cutRight`) and uniqueness up to `DIso`
  (`cutLeft_diso`, `cutRight_diso`);
* the inner faces keep their cycles (`faceSucc_cutLeft_leftFace`, `faceSucc_cutRight_rightFace`);
* the external darts of the left piece are the forward darts `ulDarts` of the upper-left arc and
  the reversed darts of `P`; for the right piece they are the darts of `P` and the backward darts
  `lrDarts` of the lower-right arc (`isOuter_cutLeft_iff`, `isOuter_cutRight_iff`); they form one
  `φ'`-cycle;
* the pieces are bipolar and `leftLen`, `rightLen` are `(ℓ, |P|)` resp. `(|P|, r)`
  (`cutLeft_spec`, `cutRight_spec`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)}

section Left

variable {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}

/-- The external darts of the left piece. -/
theorem isOuter_cutLeft_iff (hB : IsBipolar M) (hP : IsSSPath M P) (hR : IsRestriction M M' ι)
    (hr : Set.range ι = SideDarts M P true)
    (hmark : ∀ d ∈ P, ∃ d', ι d' = M.edgeInv d ∧ M'.IsOuter d') (d : Fin N') :
    M'.IsOuter d ↔ ι d ∈ M.ulDarts ∨ M.edgeInv (ι d) ∈ P := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  obtain ⟨d₀, hd₀, ho⟩ := hmark p hp
  have hb₀ : ι d₀ ∈ boundarySet M P side true :=
    (h.mem_boundary_true _).mpr (Or.inr (by rw [hd₀, M.edgeInv_invol]; exact hp))
  rw [h.isOuter_iff hR hr ho hb₀ d, h.mem_boundary_true]

theorem isOuter_cutRight_iff (hB : IsBipolar M) (hP : IsSSPath M P) (hR : IsRestriction M M' ι)
    (hr : Set.range ι = SideDarts M P false)
    (hmark : ∀ d ∈ P, ∃ d', ι d' = d ∧ M'.IsOuter d') (d : Fin N') :
    M'.IsOuter d ↔ ι d ∈ M.lrDarts ∨ ι d ∈ P := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  obtain ⟨d₀, hd₀, ho⟩ := hmark p hp
  have hb₀ : ι d₀ ∈ boundarySet M P side false :=
    (h.mem_boundary_false _).mpr (Or.inr (by rw [hd₀]; exact hp))
  rw [h.isOuter_iff hR hr ho hb₀ d, h.mem_boundary_false]

/-- The new external darts of the left piece form one `φ'`-cycle. -/
theorem sameCycle_cutLeft_outer (hB : IsBipolar M) (hP : IsSSPath M P) (hR : IsRestriction M M' ι)
    (hr : Set.range ι = SideDarts M P true) {x y : Fin N'}
    (hx : ι x ∈ M.ulDarts ∨ M.edgeInv (ι x) ∈ P) (hy : ι y ∈ M.ulDarts ∨ M.edgeInv (ι y) ∈ P) :
    M'.toCombinatorialMap.faceSucc.SameCycle x y := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  exact h.single_cycle hR hr (CutSetup.not_dp_iff hr |>.mpr ((h.mem_boundary_true _).mpr hx))
    (CutSetup.not_dp_iff hr |>.mpr ((h.mem_boundary_true _).mpr hy))

/-- The new external darts of the right piece form one `φ'`-cycle. -/
theorem sameCycle_cutRight_outer (hB : IsBipolar M) (hP : IsSSPath M P) (hR : IsRestriction M M' ι)
    (hr : Set.range ι = SideDarts M P false) {x y : Fin N'}
    (hx : ι x ∈ M.lrDarts ∨ ι x ∈ P) (hy : ι y ∈ M.lrDarts ∨ ι y ∈ P) :
    M'.toCombinatorialMap.faceSucc.SameCycle x y := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  exact h.single_cycle hR hr (CutSetup.not_dp_iff hr |>.mpr ((h.mem_boundary_false _).mpr hx))
    (CutSetup.not_dp_iff hr |>.mpr ((h.mem_boundary_false _).mpr hy))

/-- Inner faces of the left piece keep their cycle. -/
theorem faceSucc_cutLeft_leftFace (hB : IsBipolar M) (hP : IsSSPath M P)
    (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P true) (d : Fin N')
    (hq : faceOf M (ι d) ∈ LeftFaces M P) :
    ι (M'.toCombinatorialMap.faceSucc d) = M.toCombinatorialMap.faceSucc (ι d) := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  rw [leftFaces_eq hB hP] at hq
  obtain ⟨x, ⟨hxL, hxo⟩, hx⟩ := hq
  have hc : M.toCombinatorialMap.faceSucc.SameCycle x (ι d) := Quotient.exact hx
  have hLd : ι d ∈ Lset M P := lset_orbit hxL hxo hc
  exact h.restr_faceSucc_din hR hr ⟨fun ho => hxo (ho.trans hc.symm), (h.lset_iff _).mp hLd⟩

/-- Inner faces of the right piece keep their cycle. -/
theorem faceSucc_cutRight_rightFace (hB : IsBipolar M) (hP : IsSSPath M P)
    (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P false) (d : Fin N')
    (hq : faceOf M (ι d) ∈ RightFaces M P) :
    ι (M'.toCombinatorialMap.faceSucc d) = M.toCombinatorialMap.faceSucc (ι d) := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  rw [rightFaces_eq hB hP] at hq
  obtain ⟨x, ⟨hxL, hxo⟩, hx⟩ := hq
  have hc : M.toCombinatorialMap.faceSucc.SameCycle x (ι d) := Quotient.exact hx
  have hLd : ι d ∈ Rset M P := rset_orbit hxL hxo hc
  exact h.restr_faceSucc_din hR hr ⟨fun ho => hxo (ho.trans hc.symm), (h.rset_iff _).mp hLd⟩

/-- The left piece is bipolar with `leftLen = ℓ` and `rightLen = |P|`. -/
theorem cutLeft_spec (hB : IsBipolar M) (hP : IsSSPath M P) (hR : IsRestriction M M' ι)
    (hr : Set.range ι = SideDarts M P true)
    (hmark : ∀ d ∈ P, ∃ d', ι d' = M.edgeInv d ∧ M'.IsOuter d') :
    IsBipolar M' ∧ leftLen M' = leftLen M ∧ rightLen M' = P.length := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  obtain ⟨d₀, hd₀, ho⟩ := hmark p hp
  have hb₀ : ι d₀ ∈ boundarySet M P side true :=
    (h.mem_boundary_true _).mpr (Or.inr (by rw [hd₀, M.edgeInv_invol]; exact hp))
  refine ⟨h.isBipolar_restrict hR hr ho hb₀, ?_, ?_⟩
  · rw [h.leftLen_restrict hR hr ho hb₀, h.boundary_true_tail, leftLen_eq_ncard]
  · rw [h.rightLen_restrict hR hr ho hb₀, h.boundary_true_not_tail,
      ncard_edgeInv_mem_path M (IsSimplePath.nodup h.simple)]

/-- The right piece is bipolar with `leftLen = |P|` and `rightLen = r`. -/
theorem cutRight_spec (hB : IsBipolar M) (hP : IsSSPath M P) (hR : IsRestriction M M' ι)
    (hr : Set.range ι = SideDarts M P false)
    (hmark : ∀ d ∈ P, ∃ d', ι d' = d ∧ M'.IsOuter d') :
    IsBipolar M' ∧ leftLen M' = P.length ∧ rightLen M' = rightLen M := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  obtain ⟨d₀, hd₀, ho⟩ := hmark p hp
  have hb₀ : ι d₀ ∈ boundarySet M P side false :=
    (h.mem_boundary_false _).mpr (Or.inr (by rw [hd₀]; exact hp))
  refine ⟨h.isBipolar_restrict hR hr ho hb₀, ?_, ?_⟩
  · rw [h.leftLen_restrict hR hr ho hb₀, h.boundary_false_tail,
      ncard_mem_path (IsSimplePath.nodup h.simple)]
  · rw [h.rightLen_restrict hR hr ho hb₀, h.boundary_false_not_tail, rightLen_eq_ncard]

end Left

section Exists

/-- Existence of the left piece: a restriction to `SideDarts M P true` whose marked face contains the
reversed darts of `P`, together with all its properties. -/
theorem exists_cutLeft (hB : IsBipolar M) (hP : IsSSPath M P) :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin N),
      IsRestriction M M' ι ∧ Set.range ι = SideDarts M P true ∧
      (∀ d ∈ P, ∃ d', ι d' = M.edgeInv d ∧ M'.IsOuter d') ∧
      IsBipolar M' ∧ leftLen M' = leftLen M ∧ rightLen M' = P.length := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  obtain ⟨N', M', ι, hR, hr, o', ho', hout⟩ :=
    exists_restriction M h.noMissing (SideDarts M P true) (h.sideDarts_closed true) (M.edgeInv p)
      (h.seam_mem true hp).2
  have hd₀ : M'.IsOuter o' := by
    show M'.toCombinatorialMap.faceSucc.SameCycle M'.outer o'
    rw [hout]
  have hb₀ : ι o' ∈ boundarySet M P side true :=
    (h.mem_boundary_true _).mpr (Or.inr (by rw [ho', M.edgeInv_invol]; exact hp))
  have hmark : ∀ d ∈ P, ∃ d', ι d' = M.edgeInv d ∧ M'.IsOuter d' := by
    intro d hd
    have hmem : M.edgeInv d ∈ Set.range ι := by rw [hr]; exact (h.seam_mem true hd).2
    obtain ⟨d', hd'⟩ := hmem
    refine ⟨d', hd', ?_⟩
    rw [h.isOuter_iff hR hr hd₀ hb₀, hd', h.mem_boundary_true, M.edgeInv_invol]
    exact Or.inr hd
  exact ⟨N', M', ι, hR, hr, hmark, cutLeft_spec hB hP hR hr hmark⟩

theorem exists_cutRight (hB : IsBipolar M) (hP : IsSSPath M P) :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin N),
      IsRestriction M M' ι ∧ Set.range ι = SideDarts M P false ∧
      (∀ d ∈ P, ∃ d', ι d' = d ∧ M'.IsOuter d') ∧
      IsBipolar M' ∧ leftLen M' = P.length ∧ rightLen M' = rightLen M := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  obtain ⟨N', M', ι, hR, hr, o', ho', hout⟩ :=
    exists_restriction M h.noMissing (SideDarts M P false) (h.sideDarts_closed false) p
      (h.seam_mem false hp).1
  have hd₀ : M'.IsOuter o' := by
    show M'.toCombinatorialMap.faceSucc.SameCycle M'.outer o'
    rw [hout]
  have hb₀ : ι o' ∈ boundarySet M P side false :=
    (h.mem_boundary_false _).mpr (Or.inr (by rw [ho']; exact hp))
  have hmark : ∀ d ∈ P, ∃ d', ι d' = d ∧ M'.IsOuter d' := by
    intro d hd
    have hmem : d ∈ Set.range ι := by rw [hr]; exact (h.seam_mem false hd).1
    obtain ⟨d', hd'⟩ := hmem
    refine ⟨d', hd', ?_⟩
    rw [h.isOuter_iff hR hr hd₀ hb₀, hd', h.mem_boundary_false]
    exact Or.inr hd
  exact ⟨N', M', ι, hR, hr, hmark, cutRight_spec hB hP hR hr hmark⟩

end Exists

section Unique

variable {N₁ N₂ : ℕ} {M₁ : DirectedMapWithMissing (Fin N₁)} {M₂ : DirectedMapWithMissing (Fin N₂)}
  {ι₁ : Fin N₁ ↪ Fin N} {ι₂ : Fin N₂ ↪ Fin N}

/-- Uniqueness of the left piece up to `DIso`: it only depends on `S_L` and the marked face. -/
theorem cutLeft_diso (hB : IsBipolar M) (hP : IsSSPath M P) (hR₁ : IsRestriction M M₁ ι₁)
    (hr₁ : Set.range ι₁ = SideDarts M P true)
    (hm₁ : ∀ d ∈ P, ∃ d', ι₁ d' = M.edgeInv d ∧ M₁.IsOuter d')
    (hR₂ : IsRestriction M M₂ ι₂) (hr₂ : Set.range ι₂ = SideDarts M P true)
    (hm₂ : ∀ d ∈ P, ∃ d', ι₂ d' = M.edgeInv d ∧ M₂.IsOuter d') : Nonempty (DIso M₁ M₂) := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  obtain ⟨d₁, e₁, o₁⟩ := hm₁ p hp
  obtain ⟨d₂, e₂, o₂⟩ := hm₂ p hp
  exact restriction_diso hR₁ hR₂ (hr₁.trans hr₂.symm) (e₁.trans e₂.symm) o₁ o₂

/-- Uniqueness of the right piece up to `DIso`. -/
theorem cutRight_diso (hB : IsBipolar M) (hP : IsSSPath M P) (hR₁ : IsRestriction M M₁ ι₁)
    (hr₁ : Set.range ι₁ = SideDarts M P false)
    (hm₁ : ∀ d ∈ P, ∃ d', ι₁ d' = d ∧ M₁.IsOuter d')
    (hR₂ : IsRestriction M M₂ ι₂) (hr₂ : Set.range ι₂ = SideDarts M P false)
    (hm₂ : ∀ d ∈ P, ∃ d', ι₂ d' = d ∧ M₂.IsOuter d') : Nonempty (DIso M₁ M₂) := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  obtain ⟨d₁, e₁, o₁⟩ := hm₁ p hp
  obtain ⟨d₂, e₂, o₂⟩ := hm₂ p hp
  exact restriction_diso hR₁ hR₂ (hr₁.trans hr₂.symm) (e₁.trans e₂.symm) o₁ o₂

end Unique

end CutGlue

end BipolarBusemann

end
