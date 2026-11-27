/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InversePhiMap
public import BipolarBusemann.Internal.CutGlue.PiecesFaces
public import BipolarBusemann.Internal.CutGlue.PiecesVmap
public import BipolarBusemann.Internal.CutGlue.SeamOuter
public import BipolarBusemann.Internal.CutGlue.SeamGeodSide

/-!
# The face permutation of `glue ∘ cut` (packet CG9b, part 4)

Under the hypotheses of the cut (`M` bipolar, `P` its leftmost geodesic, `M'`/`M''` the two cut
pieces with embeddings `ι₁`/`ι₂`, and a seam configuration `C` for `M'` and `M''`), the dart map
`C.phiMap ι₁ ι₂` of the glue commutes with the face permutations:

* on the inner darts of a piece, the face permutation of the piece is that of `M`
  (`Din`, `CutSetup.restr_faceSucc_din`);
* along a run of the external cycle that does not turn a corner, the face permutation of the piece
  is that of `M`, since the next dart still lies on the side (`ul_faceSucc`, `lr_faceSucc`);
* the two corners of the external cycle are pinned down by the uniqueness of the external dart with
  tail at the source, resp. the sink (`InverseOuter`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open Function

section Vertex

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
  {ι : Fin N' ↪ Fin N}

/-- The tail vertex of the face successor is the head vertex, in the ambient map. -/
theorem restr_tail_phi (hR : IsRestriction M M' ι) (d : Fin N') :
    dartTailVertex M (ι (M'.toCombinatorialMap.faceSucc d)) = dartHeadVertex M (ι d) := by
  have := congrArg (vmap hR) (FaceShape.vtx_phi M' d)
  rw [vmap_tail, vmap_head] at this
  exact this

end Vertex

section Comm

variable {N N' N'' : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)} {X : XDPKind}
  {M' : DirectedMapWithMissing (Fin N')} {M'' : DirectedMapWithMissing (Fin N'')}
  {ι₁ : Fin N' ↪ Fin N} {ι₂ : Fin N'' ↪ Fin N}

theorem isSSPath_of_leftmost (hB : IsBipolar M) (hL : IsLeftmostGeodesic M X P) :
    IsSSPath M P := by
  obtain ⟨s0, hs0, -⟩ := hB.exists_source
  obtain ⟨t0, ht0, -⟩ := hB.exists_sink
  exact geod_isSSPath hB hs0 ht0 hL.1

section Left

variable (hB : IsBipolar M) (hL : IsLeftmostGeodesic M X P)
  (hR₁ : IsRestriction M M' ι₁) (hr₁ : Set.range ι₁ = SideDarts M P true)
  (hm₁ : ∀ d ∈ P, ∃ d', ι₁ d' = M.edgeInv d ∧ M'.IsOuter d')

include hB hL hR₁ hr₁ hm₁

theorem outerL_ul {a : Fin N'} (ho : M'.IsOuter a) (ht : M'.tail a) : ι₁ a ∈ M.ulDarts := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  rcases (isOuter_cutLeft_iff hB (isSSPath_of_leftmost hB hL) hR₁ hr₁ hm₁ a).mp ho with h1 | h1
  · exact h1
  · exact absurd ((hR₁.2.2.2 a).mp ht) ((FaceShape.tail_edgeInv hC.noMissing _).mp
      (hC.tail_of_mem h1))

theorem inner_left {a : Fin N'} (ha : ¬ M'.IsOuter a) :
    ι₁ (M'.toCombinatorialMap.faceSucc a) = M.toCombinatorialMap.faceSucc (ι₁ a) := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  have hout := isOuter_cutLeft_iff hB (isSSPath_of_leftmost hB hL) hR₁ hr₁ hm₁ a
  have hna : ¬ (ι₁ a ∈ M.ulDarts ∨ M.edgeInv (ι₁ a) ∈ P) := fun h => ha (hout.mpr h)
  have hmem : ι₁ a ∈ SideDarts M P true := hr₁ ▸ ⟨a, rfl⟩
  have hside : side (ι₁ a) = true := by
    by_contra hf
    have hf' : side (ι₁ a) = false := by simpa using hf
    have h2 : side (M.edgeInv (ι₁ a)) = true := by
      rcases (hC.mem_sideDarts_iff true _).mp hmem with h | h
      · exact absurd h hf
      · exact h
    rcases hC.seam_of_side_ne (by rw [hf', h2]; decide) with h | h
    · rw [hC.side_of_mem h] at hf'; exact absurd hf' (by decide)
    · exact hna (Or.inr h)
  have hno : ¬ M.IsOuter (ι₁ a) := by
    intro ho
    rcases outer_mem_arcs hC.noMissing ho with hu | hl
    · exact hna (Or.inl hu)
    · rw [hC.side_outer ho] at hside
      simp [hl.2.1] at hside
  exact hC.restr_faceSucc_din hR₁ hr₁ ⟨hno, hside⟩

theorem ul_faceSucc {a : Fin N'} (ho : M'.IsOuter a) (ht : M'.tail a)
    (ht' : M'.tail (M'.toCombinatorialMap.faceSucc a)) :
    ι₁ (M'.toCombinatorialMap.faceSucc a) = M.toCombinatorialMap.faceSucc (ι₁ a) := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  have hm := hC.noMissing
  have hu := outerL_ul hB hL hR₁ hr₁ hm₁ ho ht
  have huo : M.IsOuter (ι₁ a) := ulDarts_outer hu
  have hφo : M.IsOuter (M.toCombinatorialMap.faceSucc (ι₁ a)) := (outer_faceSucc_iff _).mpr huo
  have hφt : M.tail (M.toCombinatorialMap.faceSucc (ι₁ a)) := by
    by_contra hn
    have hne : ¬ (M.tail (ι₁ a) ↔ M.tail (M.toCombinatorialMap.faceSucc (ι₁ a))) :=
      fun h => hn (h.mp ((hR₁.2.2.2 a).mp ht))
    have hv := restr_tail_phi hR₁ a
    have htt : M.tail (ι₁ (M'.toCombinatorialMap.faceSucc a)) := (hR₁.2.2.2 _).mp ht'
    rcases hC.outer_corner huo hne with h1 | h1
    · exact not_tail_of_head_src hm (by rw [h1]; exact hC.src) ((hR₁.2.2.2 a).mp ht)
    · exact FaceShape.sink_no_tail hm (x := ι₁ (M'.toCombinatorialMap.faceSucc a))
        (by rw [hv, h1]; exact hC.snk) (Equiv.Perm.SameCycle.refl _ _) htt
  have hside : side (M.toCombinatorialMap.faceSucc (ι₁ a)) = true := by
    rw [hC.side_outer hφo]; simp [hφt]
  apply restr_faceSucc hR₁
  rw [hr₁, hC.mem_sideDarts_iff]
  exact Or.inl hside

end Left

section Right

variable (hB : IsBipolar M) (hL : IsLeftmostGeodesic M X P)
  (hR₂ : IsRestriction M M'' ι₂) (hr₂ : Set.range ι₂ = SideDarts M P false)
  (hm₂ : ∀ d ∈ P, ∃ d', ι₂ d' = d ∧ M''.IsOuter d')

include hB hL hR₂ hr₂ hm₂



theorem outerR_lr {b : Fin N''} (ho : M''.IsOuter b) (ht : ¬ M''.tail b) : ι₂ b ∈ M.lrDarts := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  rcases (isOuter_cutRight_iff hB (isSSPath_of_leftmost hB hL) hR₂ hr₂ hm₂ b).mp ho with h1 | h1
  · exact h1
  · exact absurd ((hR₂.2.2.2 b).mpr (hC.tail_of_mem h1)) ht

theorem inner_right {b : Fin N''} (hb : ¬ M''.IsOuter b) :
    ι₂ (M''.toCombinatorialMap.faceSucc b) = M.toCombinatorialMap.faceSucc (ι₂ b) := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  have hout := isOuter_cutRight_iff hB (isSSPath_of_leftmost hB hL) hR₂ hr₂ hm₂ b
  have hna : ¬ (ι₂ b ∈ M.lrDarts ∨ ι₂ b ∈ P) := fun h => hb (hout.mpr h)
  have hmem : ι₂ b ∈ SideDarts M P false := hr₂ ▸ ⟨b, rfl⟩
  have hside : side (ι₂ b) = false := by
    by_contra hf
    have hf' : side (ι₂ b) = true := by simpa using hf
    have h2 : side (M.edgeInv (ι₂ b)) = false := by
      rcases (hC.mem_sideDarts_iff false _).mp hmem with h | h
      · exact absurd h hf
      · exact h
    rcases hC.seam_of_side_ne (by rw [hf', h2]; decide) with h | h
    · exact hna (Or.inr h)
    · have := hC.side_edgeInv_of_mem h
      rw [M.edgeInv_invol] at this
      rw [this] at hf'; exact absurd hf' (by decide)
  have hno : ¬ M.IsOuter (ι₂ b) := by
    intro ho
    rcases outer_mem_arcs hC.noMissing ho with hu | hl
    · rw [hC.side_outer ho] at hside
      simp [hu.2.1] at hside
    · exact hna (Or.inl hl)
  exact hC.restr_faceSucc_din hR₂ hr₂ ⟨hno, hside⟩

theorem lr_faceSucc {b : Fin N''} (ho : M''.IsOuter b) (ht : ¬ M''.tail b)
    (ht' : ¬ M''.tail (M''.toCombinatorialMap.faceSucc b)) :
    ι₂ (M''.toCombinatorialMap.faceSucc b) = M.toCombinatorialMap.faceSucc (ι₂ b) := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  have hm := hC.noMissing
  have hl := outerR_lr hB hL hR₂ hr₂ hm₂ ho ht
  have hlo : M.IsOuter (ι₂ b) := hl.2.2
  have hφo : M.IsOuter (M.toCombinatorialMap.faceSucc (ι₂ b)) := (outer_faceSucc_iff _).mpr hlo
  have hlt : ¬ M.tail (ι₂ b) := hl.2.1
  have hφt : ¬ M.tail (M.toCombinatorialMap.faceSucc (ι₂ b)) := by
    intro hp
    have hne : ¬ (M.tail (ι₂ b) ↔ M.tail (M.toCombinatorialMap.faceSucc (ι₂ b))) :=
      fun h => hlt (h.mpr hp)
    have hv := restr_tail_phi hR₂ b
    have htt : ¬ M.tail (ι₂ (M''.toCombinatorialMap.faceSucc b)) := fun h => ht' ((hR₂.2.2.2 _).mpr h)
    rcases hC.outer_corner hlo hne with h1 | h1
    · exact htt (FaceShape.source_all_tail hm (x := ι₂ (M''.toCombinatorialMap.faceSucc b))
        (by rw [hv, h1]; exact hC.src) (Equiv.Perm.SameCycle.refl _ _))
    · exact hlt (tail_of_head_snk hm (by rw [h1]; exact hC.snk))
  have hside : side (M.toCombinatorialMap.faceSucc (ι₂ b)) = false := by
    rw [hC.side_outer hφo]; simp [hφt]
  apply restr_faceSucc hR₂
  rw [hr₂, hC.mem_sideDarts_iff]
  exact Or.inl hside

end Right

end Comm

end CutGlue

end BipolarBusemann

end
