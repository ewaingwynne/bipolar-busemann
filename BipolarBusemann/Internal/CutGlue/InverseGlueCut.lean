/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InversePhiMain
public import BipolarBusemann.Internal.CutGlue.Relabel

/-!
# `glue ∘ cut ≅ id` (packet CG9b)

`glue_cut_diso`: a bipolar map `M` is isomorphic (`DIso`) to the glue of its two cut pieces along its
leftmost geodesic.  The isomorphism is the dart bijection `SeamCfg.phiEquiv` composed with the
relabelling of the glue; it commutes with `edgeInv` and with the face permutation, hence with the
rotation, and maps the external face of the glue onto that of `M`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open Function

section GlueCut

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

/-- The dart bijection of `glue ∘ cut`. -/
def glueCutEquiv : C.Dart ≃ Fin N :=
  C.phiEquiv (seamA_map hB hL hR₁ hr₁ hm₁ C) (seamB_map hB hL hR₂ hr₂ hm₂ C) hR₁.1 hR₂.1
    (fun d h1 h2 => by
      have : d ∈ SideDarts M P true ∩ SideDarts M P false := ⟨hr₁ ▸ h1, hr₂ ▸ h2⟩
      rw [sideDarts_inter hB (isSSPath_of_leftmost hB hL)] at this
      exact this)
    (fun d => by
      have : d ∈ SideDarts M P true ∪ SideDarts M P false := by
        rw [sideDarts_union hB (isSSPath_of_leftmost hB hL)]; trivial
      rcases this with h | h
      · exact Or.inl (hr₁ ▸ h)
      · exact Or.inr (hr₂ ▸ h))

theorem glueCutEquiv_iA (a : Fin N') : glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C (C.iA a) = ι₁ a :=
  C.phiMap_iA (seamA_map hB hL hR₁ hr₁ hm₁ C) (seamB_map hB hL hR₂ hr₂ hm₂ C) hR₁.1 hR₂.1 a

theorem glueCutEquiv_iB (b : Fin N'') :
    glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C (C.iB b) = ι₂ b :=
  C.phiMap_iB (seamA_map hB hL hR₁ hr₁ hm₁ C) (seamB_map hB hL hR₂ hr₂ hm₂ C) hR₁.1 hR₂.1 b

theorem glueCutEquiv_alphaP (x : C.Dart) :
    glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C (C.alphaP x) =
      M.edgeInv (glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C x) :=
  C.phiMap_alphaP (seamA_map hB hL hR₁ hr₁ hm₁ C) (seamB_map hB hL hR₂ hr₂ hm₂ C) hR₁.1 hR₂.1 x

theorem glueCutEquiv_phiP (x : C.Dart) :
    glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C (C.phiP x) =
      M.toCombinatorialMap.faceSucc (glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C x) :=
  phiMap_phiP hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C x

theorem glueCutEquiv_tail (x : C.Dart) :
    C.tailD x ↔ M.tail (glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C x) := by
  rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [glueCutEquiv_iA, C.tailD_iA]; exact hR₁.2.2.2 a
  · rw [glueCutEquiv_iB, C.tailD_iB]; exact hR₂.2.2.2 b

theorem glueCutEquiv_outer (x : C.Dart) :
    C.glueMap.IsOuter x ↔ M.IsOuter (glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C x) := by
  have hout : C.outerD = C.iA C.yA := by
    rw [C.iA_of_not C.not_hasA_yA]; rfl
  have hMo : M.IsOuter (glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C C.outerD) := by
    rw [hout, glueCutEquiv_iA]
    exact ulDarts_outer (outerL_ul hB hL hR₁ hr₁ hm₁ C.oA (C.tail_aU C.ℓ_pos))
  rw [FaceShape.outer_iff_sameCycle hMo]
  change C.glueMap.toCombinatorialMap.faceSucc.SameCycle C.outerD x ↔ _
  rw [C.glueMap_faceSucc]
  exact sameCycle_iff_of_semiconj (glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C) C.phiP
    M.toCombinatorialMap.faceSucc (glueCutEquiv_phiP hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C) _ _

/-- **CG9 (b).** A bipolar map is isomorphic to the glue of its two cut pieces along its leftmost
geodesic.  Here `M'` and `M''` are the left and right cut pieces (restrictions to the closed sides
of the leftmost XDP geodesic `P`, with the marked outer darts of `exists_cutLeft` and
`exists_cutRight`) and `C` is any seam configuration for them (`exists_cfg`). -/
theorem glue_cut_diso {N₀ : ℕ} (e : C.Dart ≃ Fin N₀) :
    Nonempty (DIso (relabelG e C.glueMap) M) := by
  have hnm : ∀ d, ¬ M.missing d := hB.noMissing
  refine ⟨{
    e := e.symm.trans (glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C)
    edgeInv := fun d => ?_
    rot := fun d => ?_
    missing := fun d => ?_
    tail := fun d => ?_
    outer := fun d => ?_ }⟩
  · obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [relabelG_edgeInv, Equiv.symm_apply_apply, C.glueMap_edgeInv]
    exact glueCutEquiv_alphaP hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C x
  · obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [relabelG_rot, Equiv.symm_apply_apply, C.glueMap_rot]
    set Φ := glueCutEquiv hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C with hΦ
    rw [rot_eq' M (Φ x)]
    have h1 : M.toCombinatorialMap.faceSucc.symm (Φ x) = Φ (C.phiP.symm x) := by
      rw [Equiv.symm_apply_eq, ← glueCutEquiv_phiP hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C,
        Equiv.apply_symm_apply]
    rw [h1, ← glueCutEquiv_alphaP hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C]
    rfl
  · exact iff_of_false (fun h => h) (hnm _)
  · obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change C.tailD (e.symm (e x)) ↔ _
    rw [Equiv.symm_apply_apply]
    exact glueCutEquiv_tail hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C x
  · obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [relabelG_isOuter]
    exact glueCutEquiv_outer hB hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C x

end GlueCut

end CutGlue

end BipolarBusemann

end
