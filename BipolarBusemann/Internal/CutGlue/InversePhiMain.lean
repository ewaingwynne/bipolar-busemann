/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InversePhiComm

/-!
# The face permutation of `glue ∘ cut` (packet CG9b, part 5): the corners and the main commutation

The two corners of the external cycle of the glue: the last dart of `UL(M')` is followed by the first
dart of `LR(M'')` (at the sink) and the last dart of `LR(M'')` is followed by the first dart of
`UL(M')` (at the source).  Together with the inner and straight cases of part 4 this gives
`phiMap_phiP`: the dart map of the glue commutes with the face permutations.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open Function

section Main

variable {N N' N'' : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)} {X : XDPKind}
  {M' : DirectedMapWithMissing (Fin N')} {M'' : DirectedMapWithMissing (Fin N'')}
  {ι₁ : Fin N' ↪ Fin N} {ι₂ : Fin N'' ↪ Fin N}
  (hB : IsBipolar M) (hL : IsLeftmostGeodesic M X P)
  (hR₁ : IsRestriction M M' ι₁) (hr₁ : Set.range ι₁ = SideDarts M P true)
  (hm₁ : ∀ d ∈ P, ∃ d', ι₁ d' = M.edgeInv d ∧ M'.IsOuter d')
  (hR₂ : IsRestriction M M'' ι₂) (hr₂ : Set.range ι₂ = SideDarts M P false)
  (hm₂ : ∀ d ∈ P, ∃ d', ι₂ d' = d ∧ M''.IsOuter d')
  (C : SeamCfg M' M'')

include hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂

/-- The corner of the external cycle at the sink. -/
theorem corner_snk :
    ι₂ (C.bL 0) = M.toCombinatorialMap.faceSucc (ι₁ (C.aU (C.ℓ - 1))) := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  have hm := hC.noMissing
  have hu := outerL_ul hB hL hR₁ hr₁ hm₁ (C.outer_aU (C.ℓ - 1))
    (C.tail_aU (by have := C.ℓ_pos; omega))
  have huo : M.IsOuter (ι₁ (C.aU (C.ℓ - 1))) := ulDarts_outer hu
  have hl := outerR_lr hB hL hR₂ hr₂ hm₂ (C.outer_bL 0) (C.not_tail_bL C.r_pos)
  have e2 : dartTailVertex M (ι₂ (C.bL 0)) = t := by
    have h1 : IsSinkV M'' (dartTailVertex M'' (C.bL 0)) := C.snkB
    exact (hC.isSinkV_iff hR₂ hr₂ _).mp h1
  have e1 : dartTailVertex M (M.toCombinatorialMap.faceSucc (ι₁ (C.aU (C.ℓ - 1)))) = t := by
    rw [FaceShape.vtx_phi, ← restr_tail_phi hR₁, C.fA_aU_last]
    have h1 : IsSinkV M' (dartTailVertex M' (C.aL 0)) := C.snkA
    exact (hC.isSinkV_iff hR₁ hr₁ _).mp h1
  exact outer_unique_snk hB hC.src hC.snk hl.2.2 ((outer_faceSucc_iff _).mpr huo) e2 e1

/-- The corner of the external cycle at the source. -/
theorem corner_src :
    ι₁ C.yA = M.toCombinatorialMap.faceSucc (ι₂ (C.bL (C.r - 1))) := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup_of_leftmost hB hL
  have hm := hC.noMissing
  have hu := outerL_ul hB hL hR₁ hr₁ hm₁ C.oA (C.tail_aU C.ℓ_pos)
  have hl := outerR_lr hB hL hR₂ hr₂ hm₂ (C.outer_bL (C.r - 1))
    (C.not_tail_bL (by have := C.r_pos; omega))
  have e2 : dartTailVertex M (ι₁ C.yA) = s := by
    have h1 : IsSourceV M' (dartTailVertex M' C.yA) := C.srcA
    exact (hC.isSourceV_iff hR₁ hr₁ _).mp h1
  have e1 : dartTailVertex M (M.toCombinatorialMap.faceSucc (ι₂ (C.bL (C.r - 1)))) = s := by
    rw [FaceShape.vtx_phi, ← restr_tail_phi hR₂, C.fB_bL_last]
    have h1 : IsSourceV M'' (dartTailVertex M'' C.yB) := C.srcB
    exact (hC.isSourceV_iff hR₂ hr₂ _).mp h1
  exact outer_unique_src hB hC.src hC.snk (ulDarts_outer hu)
    ((outer_faceSucc_iff _).mpr hl.2.2) e2 e1

theorem comm_iA {a : Fin N'} (ha : ¬ C.hasA a) :
    C.phiMap ι₁ ι₂ (C.phiP (C.iA a)) = M.toCombinatorialMap.faceSucc (C.phiMap ι₁ ι₂ (C.iA a)) := by
  have hA := seamA_map hB hL hR₁ hr₁ hm₁ C
  have hB' := seamB_map hB hL hR₂ hr₂ hm₂ C
  rw [C.phiMap_iA hA hB' hR₁.1 hR₂.1]
  by_cases ho : M'.IsOuter a
  · rcases C.outerA_cases ho with ⟨i, hi, rfl⟩ | h
    · rw [← C.ocyc_of_lt hi]
      by_cases hi1 : i + 1 < C.ℓ
      · rw [C.phiP_ocyc (by have := C.r_pos; omega), C.ocyc_of_lt hi1,
          C.phiMap_iA hA hB' hR₁.1 hR₂.1]
        have e : M'.toCombinatorialMap.faceSucc (C.aU i) = C.aU (i + 1) := C.fA_aU i
        have := ul_faceSucc hB hL hR₁ hr₁ hm₁ (C.outer_aU i) (C.tail_aU hi)
          (by rw [e]; exact C.tail_aU hi1)
        rwa [e] at this
      · have hi' : i = C.ℓ - 1 := by omega
        rw [C.phiP_ocyc (by have := C.r_pos; omega), C.ocyc_of_ge (by omega),
          C.phiMap_iB hA hB' hR₁.1 hR₂.1, show i + 1 - C.ℓ = 0 by omega, hi']
        exact corner_snk hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C
    · exact absurd h ha
  · rw [C.phiP_iA_inner ho, C.phiMap_iA hA hB' hR₁.1 hR₂.1]
    exact inner_left hB hL hR₁ hr₁ hm₁ ho

theorem comm_iB {b : Fin N''} (hb : ¬ C.hasB b) :
    C.phiMap ι₁ ι₂ (C.phiP (C.iB b)) = M.toCombinatorialMap.faceSucc (C.phiMap ι₁ ι₂ (C.iB b)) := by
  have hA := seamA_map hB hL hR₁ hr₁ hm₁ C
  have hB' := seamB_map hB hL hR₂ hr₂ hm₂ C
  rw [C.phiMap_iB hA hB' hR₁.1 hR₂.1]
  by_cases ho : M''.IsOuter b
  · rcases C.outerB_cases ho with h | ⟨j, hj, rfl⟩
    · exact absurd h hb
    · have hoc : C.iB (C.bL j) = C.ocyc (C.ℓ + j) := by
        rw [C.ocyc_of_ge (by omega)]; simp
      rw [hoc]
      by_cases hj1 : j + 1 < C.r
      · rw [C.phiP_ocyc (by omega), C.ocyc_of_ge (by omega), C.phiMap_iB hA hB' hR₁.1 hR₂.1]
        have e : M''.toCombinatorialMap.faceSucc (C.bL j) = C.bL (j + 1) := C.fB_bL j
        have := lr_faceSucc hB hL hR₂ hr₂ hm₂ (C.outer_bL j) (C.not_tail_bL hj)
          (by rw [e]; exact C.not_tail_bL hj1)
        rw [e] at this
        rw [show C.ℓ + j + 1 - C.ℓ = j + 1 by omega]
        exact this
      · have hj' : j = C.r - 1 := by omega
        subst hj'
        rw [show C.ℓ + (C.r - 1) = C.ℓ + C.r - 1 by omega, C.phiP_ocyc_last,
          ← C.outerD_eq]
        have : C.outerD = C.iA C.yA := by
          rw [C.iA_of_not C.not_hasA_yA]; rfl
        rw [this, C.phiMap_iA hA hB' hR₁.1 hR₂.1]
        exact corner_src hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C
  · rw [C.phiP_iB_inner ho, C.phiMap_iB hA hB' hR₁.1 hR₂.1]
    exact inner_right hB hL hR₂ hr₂ hm₂ ho

/-- The dart map of the glue commutes with the face permutations. -/
theorem phiMap_phiP (x : C.Dart) :
    C.phiMap ι₁ ι₂ (C.phiP x) = M.toCombinatorialMap.faceSucc (C.phiMap ι₁ ι₂ x) := by
  rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : C.hasA a
    · obtain ⟨k, hk, rfl⟩ := ha
      rw [C.iA_aL hk]
      exact comm_iB hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C (C.not_hasB_gB_bU (by omega))
    · exact comm_iA hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C ha
  · by_cases hb : C.hasB b
    · obtain ⟨i, hi, rfl⟩ := hb
      rw [C.iB_bU hi]
      exact comm_iA hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C (C.not_hasA_gA_aL (by omega))
    · exact comm_iB hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C hb

end Main

end CutGlue

end BipolarBusemann

end
