/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InverseOuter
public import BipolarBusemann.Internal.CutGlue.InverseRange
public import BipolarBusemann.Internal.CutGlue.PartsMembership
public import BipolarBusemann.Internal.CutGlue.PiecesMain

/-!
# The dart map of `glue ∘ cut` (packet CG9b, part 2)

Let `M` be bipolar with leftmost geodesic `P`, `M'` and `M''` its left and right cut pieces
(restrictions to `SideDarts M P true/false`, with the marked outer darts), and `C` a `SeamCfg` for
`M'` and `M''`.  The map `phiMap C : C.Dart → Fin N` sends the glue dart `iA a` to `ι₁ a` and the glue
dart `iB b` to `ι₂ b`.  It is well defined (the two embeddings agree on the seam, `phiE_canon`),
bijective, and commutes with the edge involution and the orientation.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open Function

section Lists

variable {N N' N'' : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)} {X : XDPKind}
  {M' : DirectedMapWithMissing (Fin N')} {M'' : DirectedMapWithMissing (Fin N'')}
  {ι₁ : Fin N' ↪ Fin N} {ι₂ : Fin N'' ↪ Fin N}

theorem exists_cutSetup_of_leftmost (hB : IsBipolar M) (hL : IsLeftmostGeodesic M X P) :
    ∃ (side : Fin N → Bool) (s t : MapVertex M), CutSetup M P side s t := by
  obtain ⟨s0, hs0, -⟩ := hB.exists_source
  obtain ⟨t0, ht0, -⟩ := hB.exists_sink
  exact exists_cutSetup hB (geod_isSSPath hB hs0 ht0 hL.1)

section Left

variable (hB : IsBipolar M) (hL : IsLeftmostGeodesic M X P)
  (hR₁ : IsRestriction M M' ι₁) (hr₁ : Set.range ι₁ = SideDarts M P true)
  (hm₁ : ∀ d ∈ P, ∃ d', ι₁ d' = M.edgeInv d ∧ M'.IsOuter d')

include hB hL hR₁ hr₁ hm₁

theorem cutLeft_lrDarts_iff (d : Fin N') :
    d ∈ M'.lrDarts ↔ ι₁ (M'.edgeInv d) ∈ P := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  obtain ⟨s0, hs0, -⟩ := hB.exists_source
  obtain ⟨t0, ht0, -⟩ := hB.exists_sink
  have hSS := geod_isSSPath hB hs0 ht0 hL.1
  have : Nonempty (Fin N') := nonempty_of_mark hC hm₁
  have hm := hC.noMissing
  have hspec := cutLeft_spec hB hSS hR₁ hr₁ hm₁
  have hrange : ∀ p ∈ P, p ∈ Set.range ι₁ := fun p hp => hr₁ ▸ (hC.seam_mem true hp).1
  rw [hR₁.1]
  have hout := isOuter_cutLeft_iff hB hSS hR₁ hr₁ hm₁ d
  unfold DirectedMapWithMissing.lrDarts
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hnt, ho⟩
    rcases hout.mp ho with h1 | h1
    · exact absurd ((hR₁.2.2.2 d).mpr h1.2.1) hnt
    · exact h1
  · intro h1
    refine ⟨hspec.1.noMissing d, fun ht => ?_, hout.mpr (Or.inr h1)⟩
    have := hC.tail_of_mem h1
    exact (FaceShape.tail_edgeInv hm _).mp this ((hR₁.2.2.2 d).mp ht)

theorem seamA_map (C : SeamCfg M' M'') : C.seamA.map ι₁ = P := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  obtain ⟨s0, hs0, -⟩ := hB.exists_source
  obtain ⟨t0, ht0, -⟩ := hB.exists_sink
  have hSS := geod_isSSPath hB hs0 ht0 hL.1
  have : Nonempty (Fin N') := nonempty_of_mark hC hm₁
  have hspec := cutLeft_spec hB hSS hR₁ hr₁ hm₁
  have hrange : ∀ p ∈ P, p ∈ Set.range ι₁ := fun p hp => hr₁ ▸ (hC.seam_mem true hp).1
  have hgeo := restrict_geodesic hC hR₁ hr₁ hL.1
  rw [C.seamA_eq hspec.1 hgeo (fun d => (cutLeft_lrDarts_iff hB hL hR₁ hr₁ hm₁ d).trans
    (mem_pre hrange _).symm)]
  exact map_pre hrange

end Left

section Right

variable (hB : IsBipolar M) (hL : IsLeftmostGeodesic M X P)
  (hR₂ : IsRestriction M M'' ι₂) (hr₂ : Set.range ι₂ = SideDarts M P false)
  (hm₂ : ∀ d ∈ P, ∃ d', ι₂ d' = d ∧ M''.IsOuter d')

include hB hL hR₂ hr₂ hm₂

theorem seamB_map (C : SeamCfg M' M'') :
    C.seamB.map ι₂ = P := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  obtain ⟨s0, hs0, -⟩ := hB.exists_source
  obtain ⟨t0, ht0, -⟩ := hB.exists_sink
  have hSS := geod_isSSPath hB hs0 ht0 hL.1
  have : Nonempty (Fin N'') := nonempty_of_mark hC hm₂
  have hspec := cutRight_spec hB hSS hR₂ hr₂ hm₂
  have hrange : ∀ p ∈ P, p ∈ Set.range ι₂ := fun p hp => hr₂ ▸ (hC.seam_mem false hp).1
  have hgeo := restrict_geodesic hC hR₂ hr₂ hL.1
  have hmem : ∀ d, d ∈ M''.ulDarts ↔ d ∈ pre ι₂ P := by
    intro d
    rw [mem_pre hrange]
    have hout := isOuter_cutRight_iff hB hSS hR₂ hr₂ hm₂ d
    unfold DirectedMapWithMissing.ulDarts
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, ht, ho⟩
      rcases hout.mp ho with h1 | h1
      · exact absurd ((hR₂.2.2.2 d).mp ht) h1.2.1
      · exact h1
    · intro h1
      exact ⟨hspec.1.noMissing d, (hR₂.2.2.2 d).mpr (hC.tail_of_mem h1), hout.mpr (Or.inr h1)⟩
  rw [C.seamB_eq hspec.1 hgeo hmem]
  exact map_pre hrange

end Right

end Lists

end CutGlue

end BipolarBusemann

end
