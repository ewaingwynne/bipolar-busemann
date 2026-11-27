/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamAcyclic

/-!
# The glue of two maps along a seam (packet CG7, part 13): the poles

The glue has exactly one source, the image of the source of `A` (equivalently of `B`), and exactly one
sink, the image of the sink of `A` (equivalently of `B`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Relation

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

theorem vA_zero : C.vA 0 = dartTailVertex A C.yA := by
  unfold vA; rw [Nat.sub_zero, C.aL_h]

theorem vB_zero : C.vB 0 = dartTailVertex B C.yB := rfl

theorem vA_h : C.vA C.h = dartTailVertex A (A.toCombinatorialMap.faceSucc^[C.ℓ] C.yA) := by
  unfold vA; rw [Nat.sub_self]; rfl

theorem vB_h : C.vB C.h = dartTailVertex B (B.toCombinatorialMap.faceSucc^[C.h] C.yB) := rfl

theorem step_fV {x y : MapVertex A} (h : A.directedStep x y) :
    C.glueMap.directedStep (C.fV x) (C.fV y) := by
  obtain ⟨d, -, ht, hx, hy⟩ := h
  subst hx; subst hy
  refine ⟨C.iA d, fun h => h, (C.tailD_iA d).mpr ht, rfl, ?_⟩
  change Quotient.mk _ (C.glueMap.edgeInv (C.iA d)) = dartTailVertex C.glueMap (C.iA (C.gA d))
  rw [← C.alphaP_iA]; rfl

theorem step_gV {x y : MapVertex B} (h : B.directedStep x y) :
    C.glueMap.directedStep (C.gV x) (C.gV y) := by
  obtain ⟨d, -, ht, hx, hy⟩ := h
  subst hx; subst hy
  refine ⟨C.iB d, fun h => h, (C.tailD_iB d).mpr ht, rfl, ?_⟩
  change Quotient.mk _ (C.glueMap.edgeInv (C.iB d)) = dartTailVertex C.glueMap (C.iB (C.gB d))
  rw [← C.alphaP_iB]; rfl

theorem isSrc_glue : FaceShape.IsSrc C.glueMap (C.fV (dartTailVertex A C.yA)) := by
  rintro ⟨u, hu⟩
  rcases C.step_cases hu with ⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩
  · have := C.fV_injective hy
    subst this
    exact C.srcA ⟨x, hxy⟩
  · have h1 : C.gV y = C.gV (C.vB 0) := by
      rw [← C.fV_seam (by omega), C.vA_zero]; exact hy
    have := C.gV_injective h1
    subst this
    exact C.srcB ⟨x, by rw [← C.vB_zero]; exact hxy⟩

theorem isSrc_glue_unique {v : MapVertex C.glueMap} (hv : FaceShape.IsSrc C.glueMap v) :
    v = C.fV (dartTailVertex A C.yA) := by
  rcases C.vertex_cover v with ⟨u, rfl⟩ | ⟨w, rfl⟩
  · rw [C.uSrcA u (fun ⟨x, hx⟩ => hv ⟨C.fV x, C.step_fV hx⟩)]
  · have : w = dartTailVertex B C.yB := C.uSrcB w (fun ⟨x, hx⟩ => hv ⟨C.gV x, C.step_gV hx⟩)
    rw [this, ← C.vB_zero, ← C.fV_seam (by omega), C.vA_zero]

theorem isSnk_glue :
    FaceShape.IsSnk C.glueMap (C.fV (dartTailVertex A (A.toCombinatorialMap.faceSucc^[C.ℓ] C.yA))) := by
  rintro ⟨u, hu⟩
  rcases C.step_cases hu with ⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩
  · have := C.fV_injective hx
    subst this
    exact C.snkA ⟨y, hxy⟩
  · have h1 : C.gV x = C.gV (C.vB C.h) := by
      rw [← C.fV_seam (le_refl _), C.vA_h]; exact hx
    have := C.gV_injective h1
    subst this
    exact C.snkB ⟨y, by rw [← C.vB_h]; exact hxy⟩

theorem isSnk_glue_unique {v : MapVertex C.glueMap} (hv : FaceShape.IsSnk C.glueMap v) :
    v = C.fV (dartTailVertex A (A.toCombinatorialMap.faceSucc^[C.ℓ] C.yA)) := by
  rcases C.vertex_cover v with ⟨u, rfl⟩ | ⟨w, rfl⟩
  · rw [C.uSnkA u (fun ⟨x, hx⟩ => hv ⟨C.fV x, C.step_fV hx⟩)]
  · have : w = dartTailVertex B (B.toCombinatorialMap.faceSucc^[C.h] C.yB) :=
      C.uSnkB w (fun ⟨x, hx⟩ => hv ⟨C.gV x, C.step_gV hx⟩)
    rw [this, ← C.vB_h, ← C.fV_seam (le_refl _), C.vA_h]

end SeamCfg

end CutGlue

end BipolarBusemann

end
