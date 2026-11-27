module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesPlanar
public import BipolarBusemann.Internal.CutGlue.PiecesConnMain
public import BipolarBusemann.Internal.CutGlue.Restrict

/-!
# The new external face of a cut piece (packets CG4 and CG5)

Let `M'` be a restriction of the bipolar map `M` to `SideDarts M P c`, whose marked face contains a
dart `d₀` with `ι d₀` a seam dart of colour different from `c`.

* `planar_restrict`: `M'` is planar and has exactly one `φ'`-cycle `cOut = 1` without inner dart of
  colour `c` (the new external face).
* `isOuter_iff`: the external darts of `M'` are exactly the darts mapped into the *boundary set*
  `{d ∈ SideDarts M P c | d is external in M or has colour ≠ c}`; for `c = true` this is the forward
  upper-left run `ulDarts` followed by the reversed darts of `P`; for `c = false` it is `P` followed
  by the lower-right run `lrDarts` (`boundary_true`, `boundary_false`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)} {side : Fin N → Bool}
  {s t : MapVertex M}

/-- The boundary set of the side `c`: the darts of the closed side that are external in `M` or lie
on the seam. -/
def boundarySet (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (side : Fin N → Bool)
    (c : Bool) : Set (Fin N) :=
  {d | d ∈ SideDarts M P c ∧ (M.IsOuter d ∨ side d ≠ c)}

namespace CutSetup

variable (h : CutSetup M P side s t)

include h

theorem sideDarts_closed (c : Bool) : ∀ x ∈ SideDarts M P c, M.edgeInv x ∈ SideDarts M P c := by
  intro x hx
  rw [h.mem_sideDarts_iff] at hx ⊢
  rw [M.edgeInv_invol]; exact hx.symm

theorem planar_restrict {c : Bool} {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')}
    {ι : Fin N' ↪ Fin N} (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P c) :
    M'.toCombinatorialMap.IsPlanar ∧ cOut M side c M' ι = 1 := by
  have hconn := h.isConnected_restrict hR hr
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  have hmem : p ∈ SideDarts M P (!c) := (h.seam_mem (!c) hp).1
  obtain ⟨N₂, M₂, ι₂, hR₂, hr₂, -⟩ := exists_restriction M h.noMissing (SideDarts M P (!c))
    (h.sideDarts_closed (!c)) p hmem
  have hconn₂ := h.isConnected_restrict hR₂ hr₂
  cases c
  · obtain ⟨-, e2, -, e4⟩ := h.eulerChar_eq_two hR₂ hr₂ hR hr hconn₂ hconn
    exact ⟨⟨hconn, e2⟩, e4⟩
  · obtain ⟨e1, -, e3, -⟩ := h.eulerChar_eq_two hR hr hR₂ hr₂ hconn hconn₂
    exact ⟨⟨hconn, e1⟩, e3⟩

theorem seam_of_side_ne {d : Fin N} (hd : side d ≠ side (M.edgeInv d)) : d ∈ P ∨ M.edgeInv d ∈ P := by
  by_contra hn
  exact hd (h.col.2.2.2 d hn).symm

theorem mem_boundary_true (d : Fin N) :
    d ∈ boundarySet M P side true ↔ d ∈ M.ulDarts ∨ M.edgeInv d ∈ P := by
  have hm := h.noMissing
  unfold boundarySet
  simp only [Set.mem_ofPred_eq, h.mem_sideDarts_iff]
  constructor
  · rintro ⟨hS, hb⟩
    by_cases hs : side d = true
    · -- then d is outer
      rcases hb with ho | hne
      · by_cases ht : M.tail d
        · exact Or.inl ⟨hm d, ht, ho⟩
        · have := h.side_outer ho
          simp [ht] at this
          rw [hs] at this; exact absurd this (by decide)
      · exact absurd hs hne
    · have hsf : side d = false := by simpa using hs
      have h2 : side (M.edgeInv d) = true := by
        rcases hS with h1 | h1
        · exact absurd h1 hs
        · exact h1
      have hseam := h.seam_of_side_ne (by rw [hsf, h2]; decide)
      rcases hseam with h3 | h3
      · rw [h.side_of_mem h3] at hsf; exact absurd hsf (by decide)
      · exact Or.inr h3
  · rintro (hu | hp)
    · have := h.col.1 d (Or.inl hu)
      exact ⟨Or.inl this, Or.inl (ulDarts_outer hu)⟩
    · have h1 := h.side_edgeInv_of_mem hp
      rw [M.edgeInv_invol] at h1
      have h2 := h.side_of_mem hp
      exact ⟨Or.inr h2, Or.inr (by rw [h1]; decide)⟩

theorem mem_boundary_false (d : Fin N) :
    d ∈ boundarySet M P side false ↔ d ∈ M.lrDarts ∨ d ∈ P := by
  have hm := h.noMissing
  unfold boundarySet
  simp only [Set.mem_ofPred_eq, h.mem_sideDarts_iff]
  constructor
  · rintro ⟨hS, hb⟩
    by_cases hs : side d = false
    · rcases hb with ho | hne
      · by_cases ht : M.tail d
        · have := h.side_outer ho
          simp [ht] at this
          rw [hs] at this; exact absurd this (by decide)
        · exact Or.inl ⟨hm d, ht, ho⟩
      · exact absurd hs hne
    · have hst : side d = true := by simpa using hs
      have h2 : side (M.edgeInv d) = false := by
        rcases hS with h1 | h1
        · exact absurd h1 hs
        · exact h1
      have hseam := h.seam_of_side_ne (by rw [hst, h2]; decide)
      rcases hseam with h3 | h3
      · exact Or.inr h3
      · have := h.side_edgeInv_of_mem h3
        rw [M.edgeInv_invol] at this
        rw [hst] at this; exact absurd this (by decide)
  · rintro (hl | hp)
    · have := h.col.2.1 d (Or.inl hl)
      exact ⟨Or.inl this, Or.inl hl.2.2⟩
    · have h1 := h.side_edgeInv_of_mem hp
      have h2 := h.side_of_mem hp
      exact ⟨Or.inr h1, Or.inr (by rw [h2]; decide)⟩

theorem boundary_true_tail :
    {d | d ∈ boundarySet M P side true ∧ M.tail d} = M.ulDarts := by
  ext d
  simp only [Set.mem_ofPred_eq, h.mem_boundary_true]
  constructor
  · rintro ⟨hu | hp, ht⟩
    · exact hu
    · exact absurd ht (by
        have := h.tail_of_mem hp
        exact (FaceShape.tail_edgeInv h.noMissing d).mp this)
  · intro hu; exact ⟨Or.inl hu, ulDarts_tail hu⟩

theorem boundary_true_not_tail :
    {d | d ∈ boundarySet M P side true ∧ ¬ M.tail d} = {d | M.edgeInv d ∈ P} := by
  ext d
  simp only [Set.mem_ofPred_eq, h.mem_boundary_true]
  constructor
  · rintro ⟨hu | hp, ht⟩
    · exact absurd (ulDarts_tail hu) ht
    · exact hp
  · intro hp
    refine ⟨Or.inr hp, ?_⟩
    have := h.tail_of_mem hp
    exact (FaceShape.tail_edgeInv h.noMissing d).mp this

theorem boundary_false_tail :
    {d | d ∈ boundarySet M P side false ∧ M.tail d} = {d | d ∈ P} := by
  ext d
  simp only [Set.mem_ofPred_eq, h.mem_boundary_false]
  constructor
  · rintro ⟨hl | hp, ht⟩
    · exact absurd ht hl.2.1
    · exact hp
  · intro hp; exact ⟨Or.inr hp, h.tail_of_mem hp⟩

theorem boundary_false_not_tail :
    {d | d ∈ boundarySet M P side false ∧ ¬ M.tail d} = M.lrDarts := by
  ext d
  simp only [Set.mem_ofPred_eq, h.mem_boundary_false]
  constructor
  · rintro ⟨hl | hp, ht⟩
    · exact hl
    · exact absurd (h.tail_of_mem hp) ht
  · intro hl; exact ⟨Or.inl hl, hl.2.1⟩

variable {c : Bool} {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}
  (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P c)

include hR hr

omit h hR in
theorem not_dp_iff {d : Fin N'} : d ∉ Dp M side c ι ↔ ι d ∈ boundarySet M P side c := by
  have hmem : ι d ∈ SideDarts M P c := hr ▸ ⟨d, rfl⟩
  unfold Dp boundarySet Din
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hnd
    refine ⟨hmem, ?_⟩
    by_cases ho : M.IsOuter (ι d)
    · exact Or.inl ho
    · exact Or.inr (fun hs => hnd ⟨ho, hs⟩)
  · rintro ⟨-, hb⟩ ⟨ho, hs⟩
    rcases hb with hb | hb
    · exact ho hb
    · exact hb hs

/-- All darts of the new external face lie in one `φ'`-cycle. -/
theorem single_cycle {x y : Fin N'} (hx : x ∉ Dp M side c ι) (hy : y ∉ Dp M side c ι) :
    M'.toCombinatorialMap.faceSucc.SameCycle x y := by
  obtain ⟨-, h1⟩ := h.planar_restrict hR hr
  have hcl : ∀ z, z ∉ Dp M side c ι →
      Quotient.mk (Equiv.Perm.SameCycle.setoid M'.toCombinatorialMap.faceSucc) z ∈
        (cycMeet M'.toCombinatorialMap.faceSucc (Dp M side c ι))ᶜ := by
    intro z hz hmem
    obtain ⟨w, hw, hwz⟩ := hmem
    have hc : M'.toCombinatorialMap.faceSucc.SameCycle w z := (cyc_mk_eq_iff _ _ _).mp hwz
    exact hz (mem_of_sameCycle_inv _ _ (h.dp_invariant hR hr) hw hc)
  unfold cOut at h1
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  have e1 := hcl x hx
  have e2 := hcl y hy
  rw [ha, Set.mem_singleton_iff] at e1 e2
  exact (cyc_mk_eq_iff _ _ _).mp (e1.trans e2.symm)

/-- The external darts of the restriction, given that its marked face contains a boundary dart. -/
theorem isOuter_iff {d₀ : Fin N'} (hd₀ : M'.IsOuter d₀) (hb₀ : ι d₀ ∈ boundarySet M P side c)
    (d : Fin N') : M'.IsOuter d ↔ ι d ∈ boundarySet M P side c := by
  rw [← not_dp_iff hr]
  have hd₀' : d₀ ∉ Dp M side c ι := (not_dp_iff hr).mpr hb₀
  constructor
  · intro ho hd
    have : M'.toCombinatorialMap.faceSucc.SameCycle d₀ d := hd₀.symm.trans ho
    exact hd₀' (mem_of_sameCycle_inv _ _ (h.dp_invariant hR hr) hd this.symm)
  · intro hd
    exact hd₀.trans (h.single_cycle hR hr hd₀' hd)

end CutSetup

end CutGlue

end BipolarBusemann

end
