/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Internal.CutGlue.SeamEuler
public import BipolarBusemann.Internal.CutGlue.SeamIso
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# The glue of two bipolar maps along a seam (packet CG7, part 18): the glued bipolar map

For bipolar maps `A` and `B` with `rightLen A = leftLen B = h` there is a `SeamCfg A B` with
`ℓ = leftLen A`, `h`, `r = rightLen B` (`exists_cfg`), and the glue of `A` and `B` is a bipolar map
with `leftLen = ℓ` and `rightLen = r` (`isBipolar_glueFin`, `leftLen_glueFin`, `rightLen_glueFin`),
having `numEdges A + numEdges B - h` edges.  `glueRep` is the glue of representatives
`A : Rep nA ℓ h`, `B : Rep nB h r`, as a representative `Rep (nA + nB - h) ℓ r`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Relation

section Cfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}

theorem exists_cfg (hA : IsBipolar A) (hB : IsBipolar B) (hAB : rightLen A = leftLen B) :
    ∃ C : SeamCfg A B, C.ℓ = leftLen A ∧ C.h = rightLen A ∧ C.r = rightLen B := by
  obtain ⟨s, hs, us⟩ := hA.exists_source
  obtain ⟨t, ht, ut⟩ := hA.exists_sink
  obtain ⟨s', hs', us'⟩ := hB.exists_source
  obtain ⟨t', ht', ut'⟩ := hB.exists_sink
  obtain ⟨y, a, c, hy, hsh, hys, hyt, ha, hc⟩ := FaceShape.outer_shape hA hs ht
  obtain ⟨y', a', c', hy', hsh', hys', hyt', ha', hc'⟩ := FaceShape.outer_shape hB hs' ht'
  have hac : a' = c := by rw [ha', hc, hAB]
  subst hac
  have hapos : 0 < a := hsh.1
  have hapos' : 0 < a' := hsh'.1
  refine ⟨⟨y, y', a, a', c', hA.noMissing, hB.noMissing, hsh, hsh', hy, hy', hA.acyclic,
    hB.acyclic, hA.planar, hB.planar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ha, ?_, hc'⟩
  · rw [hys]; exact hs
  · intro w hw; rw [hys]; exact us w hw
  · have : dartTailVertex A (A.toCombinatorialMap.faceSucc^[a] y) = t := by
      rw [← hyt, ← FaceShape.vtx_phi, ← Function.iterate_succ_apply' A.toCombinatorialMap.faceSucc,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hapos]
    rw [this]; exact ht
  · intro w hw
    have : dartTailVertex A (A.toCombinatorialMap.faceSucc^[a] y) = t := by
      rw [← hyt, ← FaceShape.vtx_phi, ← Function.iterate_succ_apply' A.toCombinatorialMap.faceSucc,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hapos]
    rw [this]; exact ut w hw
  · rw [hys']; exact hs'
  · intro w hw; rw [hys']; exact us' w hw
  · have : dartTailVertex B (B.toCombinatorialMap.faceSucc^[a'] y') = t' := by
      rw [← hyt', ← FaceShape.vtx_phi, ← Function.iterate_succ_apply' B.toCombinatorialMap.faceSucc,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hapos']
    rw [this]; exact ht'
  · intro w hw
    have : dartTailVertex B (B.toCombinatorialMap.faceSucc^[a'] y') = t' := by
      rw [← hyt', ← FaceShape.vtx_phi, ← Function.iterate_succ_apply' B.toCombinatorialMap.faceSucc,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hapos']
    rw [this]; exact ut' w hw
  · exact hc

end Cfg

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

theorem isOuter_iA_yA : C.glueMap.IsOuter (C.iA C.yA) := by
  rw [C.iA_of_not C.not_hasA_yA]
  exact Equiv.Perm.SameCycle.refl _ _

theorem isOuter_iB_bL_zero : C.glueMap.IsOuter (C.iB (C.bL 0)) := by
  rw [C.isOuter_iff]
  refine ⟨C.ℓ, by have := C.r_pos; omega, ?_⟩
  rw [C.ocyc_of_ge (lt_irrefl _), Nat.sub_self]

theorem tail_iB_bL_zero :
    dartTailVertex C.glueMap (C.iB (C.bL 0)) =
      C.fV (dartTailVertex A (A.toCombinatorialMap.faceSucc^[C.ℓ] C.yA)) := by
  rw [← C.vA_h, C.fV_seam (le_refl _)]
  change C.gV (dartTailVertex B (C.bL 0)) = C.gV (C.vB C.h)
  unfold vB
  rw [C.bU_h]

/-- The glue as a bipolar map: all the hypotheses of `IsBipolar` on the glue darts. -/
theorem isBipolar_glueFin {N : ℕ} (e : C.Dart ≃ Fin N) :
    IsBipolar (relabelG e C.glueMap) := by
  refine isBipolar_relabelG e C.glueMap C.glueMap_noMissing C.planar_glue C.acyclic_glue
    ⟨_, C.isSrc_glue, fun w hw => C.isSrc_glue_unique hw⟩
    ⟨_, C.isSnk_glue, fun w hw => C.isSnk_glue_unique hw⟩ ?_ ?_
  · intro v hv
    rw [C.isSrc_glue_unique hv]
    exact ⟨C.iA C.yA, C.isOuter_iA_yA, rfl⟩
  · intro v hv
    rw [C.isSnk_glue_unique hv]
    exact ⟨C.iB (C.bL 0), C.isOuter_iB_bL_zero, C.tail_iB_bL_zero⟩

theorem leftLen_glueFin {N : ℕ} (e : C.Dart ≃ Fin N) :
    leftLen (relabelG e C.glueMap) = C.ℓ := by
  rw [leftLen_relabelG]; exact C.card_left

theorem rightLen_glueFin {N : ℕ} (e : C.Dart ≃ Fin N) :
    rightLen (relabelG e C.glueMap) = C.r := by
  rw [rightLen_relabelG]; exact C.card_right

end SeamCfg

/-- The glue of two representatives along their common boundary of length `h`: a representative
`Rep (nA + nB - h) ℓ r`.  (The seam data is chosen by `exists_cfg`.) -/
def glueCfg {nA nB ℓ h r : ℕ} (A : Rep nA ℓ h) (B : Rep nB h r) :
    SeamCfg A.1 B.1 :=
  Classical.choose (exists_cfg A.2.1 B.2.1 (A.2.2.2.trans B.2.2.1.symm))

theorem glueCfg_spec {nA nB ℓ h r : ℕ} (A : Rep nA ℓ h) (B : Rep nB h r) :
    (glueCfg A B).ℓ = ℓ ∧ (glueCfg A B).h = h ∧ (glueCfg A B).r = r := by
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (exists_cfg A.2.1 B.2.1
    (A.2.2.2.trans B.2.2.1.symm))
  exact ⟨h1.trans A.2.2.1, h2.trans A.2.2.2, h3.trans B.2.2.2⟩

theorem glueCfg_card {nA nB ℓ h r : ℕ} (A : Rep nA ℓ h) (B : Rep nB h r) :
    Fintype.card (glueCfg A B).Dart = 2 * (nA + nB - h) := by
  have h1 := (glueCfg A B).card_dart
  have h2 := (glueCfg_spec A B).2.1
  omega

/-- The bijection of the glue darts with `Fin (2 * (nA + nB - h))`. -/
def glueEquiv {nA nB ℓ h r : ℕ} (A : Rep nA ℓ h) (B : Rep nB h r) :
    (glueCfg A B).Dart ≃ Fin (2 * (nA + nB - h)) :=
  (Fintype.equivFin _).trans (finCongr (glueCfg_card A B))

/-- The glue of `A : Rep nA ℓ h` and `B : Rep nB h r`. -/
def glueRep {nA nB ℓ h r : ℕ} (A : Rep nA ℓ h) (B : Rep nB h r) : Rep (nA + nB - h) ℓ r :=
  ⟨relabelG (glueEquiv A B) (glueCfg A B).glueMap,
    (glueCfg A B).isBipolar_glueFin _,
    ((glueCfg A B).leftLen_glueFin _).trans (glueCfg_spec A B).1,
    ((glueCfg A B).rightLen_glueFin _).trans (glueCfg_spec A B).2.2⟩

end CutGlue

end BipolarBusemann

end
