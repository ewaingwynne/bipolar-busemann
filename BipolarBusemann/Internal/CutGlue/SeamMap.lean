/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamPerm

/-!
# The glue of two maps along a seam (packet CG7, part 4): the glued directed map

The directed map `SeamCfg.glueMap` on the glue darts `SeamCfg.Dart`: edge involution `alphaP`, rotation
`alphaP * phiP⁻¹`, forward darts as in `A` and `B`, no missing edges, and the outer dart `inl yA`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

/-- The rotation of the glue. -/
def rotP : Equiv.Perm C.Dart := C.alphaP * C.phiP⁻¹

/-- The combinatorial map of the glue. -/
def cm : CombinatorialMap C.Dart where
  edgeInv := C.alphaP
  edgeInv_invol := C.alphaD_alphaD
  edgeInv_ne := C.alphaD_ne
  rot := C.rotP

theorem cm_faceSucc : C.cm.faceSucc = C.phiP := by
  change (C.alphaP * C.phiP⁻¹)⁻¹ * C.alphaP = C.phiP
  rw [mul_inv_rev, inv_inv, mul_assoc]
  have : C.alphaP⁻¹ * C.alphaP = 1 := inv_mul_cancel _
  rw [this, mul_one]

/-- The forward darts of the glue. -/
def tailD (x : C.Dart) : Prop :=
  match x.1 with
  | Sum.inl a => A.tail a
  | Sum.inr b => B.tail b

theorem tailD_inl {a : Fin NA} (hx : C.canon (Sum.inl a) = Sum.inl a) :
    C.tailD ⟨Sum.inl a, hx⟩ ↔ A.tail a := Iff.rfl

theorem tailD_inr {b : Fin NB} (hx : C.canon (Sum.inr b) = Sum.inr b) :
    C.tailD ⟨Sum.inr b, hx⟩ ↔ B.tail b := Iff.rfl

theorem tailD_alphaD (x : C.Dart) : C.tailD x ↔ ¬ C.tailD (C.alphaD x) := by
  obtain ⟨x, hx⟩ := x
  rcases x with a | b
  · have ha := C.not_hasA_of_valid hx
    by_cases h2 : C.hasA (C.gA a)
    · obtain ⟨k, hk, hk'⟩ := h2
      have e1 : C.alphaT (Sum.inl a) = Sum.inr (C.gB (C.bU (C.h - 1 - k))) := by
        simp only [alphaT, rawAlpha, canon_inl, hk', C.canA_aL hk]
      have e2 : a = C.gA (C.aL k) := by rw [← hk', C.gA_gA]
      have t1 : A.tail a := by rw [e2]; exact C.tail_gA_aL hk
      have t2 : ¬ B.tail (C.gB (C.bU (C.h - 1 - k))) := C.not_tail_gB_bU (by omega)
      change A.tail a ↔ ¬ (match C.alphaT (Sum.inl a) with
        | Sum.inl a => A.tail a | Sum.inr b => B.tail b)
      rw [e1]
      exact ⟨fun _ => t2, fun _ => t1⟩
    · have e1 : C.alphaT (Sum.inl a) = Sum.inl (C.gA a) := by
        simp only [alphaT, rawAlpha, canon_inl, C.canA_of_not h2]
      change A.tail a ↔ ¬ (match C.alphaT (Sum.inl a) with
        | Sum.inl a => A.tail a | Sum.inr b => B.tail b)
      rw [e1]
      exact A.tail_iff a (C.nmA a)
  · have hb := C.not_hasB_of_valid hx
    by_cases h2 : C.hasB (C.gB b)
    · obtain ⟨i, hi, hi'⟩ := h2
      have e1 : C.alphaT (Sum.inr b) = Sum.inl (C.gA (C.aL (C.h - 1 - i))) := by
        simp only [alphaT, rawAlpha, canon_inr, hi', C.canB_bU hi]
      have e2 : b = C.gB (C.bU i) := by rw [← hi', C.gB_gB]
      have t1 : ¬ B.tail b := by rw [e2]; exact C.not_tail_gB_bU hi
      have t2 : A.tail (C.gA (C.aL (C.h - 1 - i))) := C.tail_gA_aL (by omega)
      change B.tail b ↔ ¬ (match C.alphaT (Sum.inr b) with
        | Sum.inl a => A.tail a | Sum.inr b => B.tail b)
      rw [e1]
      exact ⟨fun h => absurd h t1, fun h => absurd t2 h⟩
    · have e1 : C.alphaT (Sum.inr b) = Sum.inr (C.gB b) := by
        simp only [alphaT, rawAlpha, canon_inr, C.canB_of_not h2]
      change B.tail b ↔ ¬ (match C.alphaT (Sum.inr b) with
        | Sum.inl a => A.tail a | Sum.inr b => B.tail b)
      rw [e1]
      exact B.tail_iff b (C.nmB b)

/-- The outer dart of the glue. -/
def outerD : C.Dart := ⟨Sum.inl C.yA, C.inl_valid C.not_hasA_yA⟩

/-- The glued directed map on the glue darts. -/
def glueMap : DirectedMapWithMissing C.Dart where
  toCombinatorialMap := C.cm
  missing := fun _ => False
  missing_edgeInv := fun _ => Iff.rfl
  tail := C.tailD
  tail_iff := fun d _ => C.tailD_alphaD d
  tail_missing := fun _ h => h.elim
  outer := C.outerD
  missing_outer := fun _ h => h.elim

theorem glueMap_edgeInv : C.glueMap.toCombinatorialMap.edgeInv = C.alphaP := rfl

theorem glueMap_rot : C.glueMap.toCombinatorialMap.rot = C.rotP := rfl

theorem glueMap_faceSucc : C.glueMap.toCombinatorialMap.faceSucc = C.phiP := C.cm_faceSucc

theorem glueMap_noMissing (d : C.Dart) : ¬ C.glueMap.missing d := fun h => h

end SeamCfg

end CutGlue

end BipolarBusemann

end
