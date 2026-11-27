/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamMap

/-!
# The glue of two maps along a seam (packet CG7, part 5): the rotation of the glue

The embeddings `iA : Fin NA → Dart` and `iB : Fin NB → Dart` of the darts of `A` and `B` into the
glue (the seam darts of `A` and `B` are identified), and the four rules describing the rotation of
the glue on them:

* `rotP (iA a) = iA (rot a)` unless `a` lies on the right boundary of `A` or `a = yA`;
* `rotP (iB b) = iB (rot b)` unless `b` lies on the left boundary of `B` or `b = bL 0`;
* `rotP (iA yA) = iB (rot yB)` and `rotP (iB (bL 0)) = iA (rot (aL 0))` (the two corners where the
  outer cycle changes from `A` to `B`).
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

/-- The rotation of `A`. -/
abbrev sA (_C : SeamCfg A B) : Equiv.Perm (Fin NA) := A.toCombinatorialMap.rot
/-- The rotation of `B`. -/
abbrev sB (_C : SeamCfg A B) : Equiv.Perm (Fin NB) := B.toCombinatorialMap.rot

theorem fA_symm (x : Fin NA) : C.fA.symm x = C.gA (C.sA x) := by
  rw [Equiv.symm_apply_eq]
  change x = A.toCombinatorialMap.rot.symm (A.toCombinatorialMap.edgeInv
    (A.toCombinatorialMap.edgeInv (A.toCombinatorialMap.rot x)))
  rw [A.toCombinatorialMap.edgeInv_invol]; simp

theorem fB_symm (x : Fin NB) : C.fB.symm x = C.gB (C.sB x) := by
  rw [Equiv.symm_apply_eq]
  change x = B.toCombinatorialMap.rot.symm (B.toCombinatorialMap.edgeInv
    (B.toCombinatorialMap.edgeInv (B.toCombinatorialMap.rot x)))
  rw [B.toCombinatorialMap.edgeInv_invol]; simp

theorem fA_gA_sA (a : Fin NA) : C.fA (C.gA (C.sA a)) = a := by
  rw [← C.fA_symm]; simp

theorem fB_gB_sB (b : Fin NB) : C.fB (C.gB (C.sB b)) = b := by
  rw [← C.fB_symm]; simp

/-! ### The embeddings -/

/-- The embedding of the darts of `A` into the glue. -/
def iA (a : Fin NA) : C.Dart := C.toDart (Sum.inl a)

/-- The embedding of the darts of `B` into the glue. -/
def iB (b : Fin NB) : C.Dart := C.toDart (Sum.inr b)

theorem iA_val (a : Fin NA) : (C.iA a).1 = C.canA a := rfl

theorem iB_val (b : Fin NB) : (C.iB b).1 = C.canB b := rfl

theorem iA_of_not {a : Fin NA} (ha : ¬ C.hasA a) : C.iA a = ⟨Sum.inl a, C.inl_valid ha⟩ :=
  Subtype.ext (by rw [C.iA_val, C.canA_of_not ha])

theorem iB_of_not {b : Fin NB} (hb : ¬ C.hasB b) : C.iB b = ⟨Sum.inr b, C.inr_valid hb⟩ :=
  Subtype.ext (by rw [C.iB_val, C.canB_of_not hb])

theorem iA_aL {k : ℕ} (hk : k < C.h) :
    C.iA (C.aL k) = C.iB (C.gB (C.bU (C.h - 1 - k))) := by
  apply Subtype.ext
  rw [C.iA_val, C.iB_val, C.canA_aL hk, C.canB_of_not (C.not_hasB_gB_bU (by omega))]

theorem iB_bU {i : ℕ} (hi : i < C.h) :
    C.iB (C.bU i) = C.iA (C.gA (C.aL (C.h - 1 - i))) := by
  apply Subtype.ext
  rw [C.iA_val, C.iB_val, C.canB_bU hi, C.canA_of_not (C.not_hasA_gA_aL (by omega))]

theorem iA_injective : Function.Injective C.iA := by
  intro a a' h
  have h' := congrArg Subtype.val h
  rw [C.iA_val, C.iA_val] at h'
  by_cases ha : C.hasA a <;> by_cases ha' : C.hasA a'
  · obtain ⟨k, hk, rfl⟩ := ha
    obtain ⟨k', hk', rfl⟩ := ha'
    rw [C.canA_aL hk, C.canA_aL hk', Sum.inr.injEq] at h'
    have := C.bU_inj (by omega) (by omega) (C.gB.injective h')
    rw [show k = k' by omega]
  · obtain ⟨k, hk, rfl⟩ := ha
    rw [C.canA_aL hk, C.canA_of_not ha'] at h'
    cases h'
  · obtain ⟨k, hk, rfl⟩ := ha'
    rw [C.canA_aL hk, C.canA_of_not ha] at h'
    cases h'
  · rw [C.canA_of_not ha, C.canA_of_not ha', Sum.inl.injEq] at h'
    exact h'

theorem iB_injective : Function.Injective C.iB := by
  intro b b' h
  have h' := congrArg Subtype.val h
  rw [C.iB_val, C.iB_val] at h'
  by_cases hb : C.hasB b <;> by_cases hb' : C.hasB b'
  · obtain ⟨k, hk, rfl⟩ := hb
    obtain ⟨k', hk', rfl⟩ := hb'
    rw [C.canB_bU hk, C.canB_bU hk', Sum.inl.injEq] at h'
    have := C.aL_inj (by omega) (by omega) (C.gA.injective h')
    rw [show k = k' by omega]
  · obtain ⟨k, hk, rfl⟩ := hb
    rw [C.canB_bU hk, C.canB_of_not hb'] at h'
    cases h'
  · obtain ⟨k, hk, rfl⟩ := hb'
    rw [C.canB_bU hk, C.canB_of_not hb] at h'
    cases h'
  · rw [C.canB_of_not hb, C.canB_of_not hb', Sum.inr.injEq] at h'
    exact h'

/-! ### The edge involution on the embeddings -/

theorem alphaT_canA (d : Fin NA) : C.alphaT (C.canA d) = C.canA (C.gA d) := by
  by_cases hd : C.hasA d
  · obtain ⟨k, hk, rfl⟩ := hd
    rw [C.canA_aL hk]
    simp only [alphaT, rawAlpha, C.gB_gB, canon_inr, C.canB_bU (show C.h - 1 - k < C.h by omega)]
    rw [show C.h - 1 - (C.h - 1 - k) = k by omega, C.canA_of_not (C.not_hasA_gA_aL hk)]
  · rw [C.canA_of_not hd]
    simp only [alphaT, rawAlpha, canon_inl]

theorem alphaT_canB (d : Fin NB) : C.alphaT (C.canB d) = C.canB (C.gB d) := by
  by_cases hd : C.hasB d
  · obtain ⟨i, hi, rfl⟩ := hd
    rw [C.canB_bU hi]
    simp only [alphaT, rawAlpha, C.gA_gA, canon_inl, C.canA_aL (show C.h - 1 - i < C.h by omega)]
    rw [show C.h - 1 - (C.h - 1 - i) = i by omega, C.canB_of_not (C.not_hasB_gB_bU hi)]
  · rw [C.canB_of_not hd]
    simp only [alphaT, rawAlpha, canon_inr]

theorem alphaP_iA (a : Fin NA) : C.alphaP (C.iA a) = C.iA (C.gA a) :=
  Subtype.ext (C.alphaT_canA a)

theorem alphaP_iB (b : Fin NB) : C.alphaP (C.iB b) = C.iB (C.gB b) :=
  Subtype.ext (C.alphaT_canB b)

theorem alphaP_alphaP (x : C.Dart) : C.alphaP (C.alphaP x) = x := C.alphaD_alphaD x

theorem rotP_eq_iff (x z : C.Dart) : C.rotP x = z ↔ C.phiP (C.alphaP z) = x := by
  have h1 : C.rotP x = C.alphaP (C.phiP.symm x) := rfl
  rw [h1]
  constructor
  · rintro rfl
    rw [C.alphaP_alphaP]
    exact C.phiP.apply_symm_apply x
  · intro h
    have : C.alphaP z = C.phiP.symm x := by rw [← h, Equiv.symm_apply_apply]
    rw [← this, C.alphaP_alphaP]

/-! ### The rotation rules -/

theorem sA_eq (a : Fin NA) : C.gA (C.sA a) = C.fA.symm a := (C.fA_symm a).symm

theorem sB_eq (b : Fin NB) : C.gB (C.sB b) = C.fB.symm b := (C.fB_symm b).symm

theorem rotP_iA {a : Fin NA} (ha : ¬ C.hasA a) (hne : a ≠ C.yA) :
    C.rotP (C.iA a) = C.iA (C.sA a) := by
  rw [C.rotP_eq_iff, C.alphaP_iA]
  set w := C.gA (C.sA a) with hw
  have hfw : C.fA w = a := C.fA_gA_sA a
  have hw1 : ¬ C.hasA w := by
    rintro ⟨k, hk, hk'⟩
    rw [hk', C.fA_aL] at hfw
    by_cases hk2 : k + 1 < C.h
    · exact ha ⟨k + 1, hk2, hfw.symm⟩
    · have : k + 1 = C.h := by omega
      rw [this, C.aL_h] at hfw
      exact hne hfw.symm
  have hw2 : w ≠ C.aU (C.ℓ - 1) := by
    intro h
    rw [h, C.fA_aU_last] at hfw
    exact ha ⟨0, C.h_pos, hfw.symm⟩
  rw [C.iA_of_not hw1, C.iA_of_not ha]
  apply Subtype.ext
  change C.phiT (Sum.inl w) = Sum.inl a
  rw [C.phiT_inl_of_ne hw1 hw2, hfw]

theorem rotP_iA_yA : C.rotP (C.iA C.yA) = C.iB (C.sB C.yB) := by
  rw [C.rotP_eq_iff, C.alphaP_iB]
  set w := C.gB (C.sB C.yB) with hw
  have hfw : C.fB w = C.yB := C.fB_gB_sB C.yB
  have hw0 : w = C.bL (C.r - 1) := by
    apply C.fB.injective
    rw [hfw, C.fB_bL_last]
  have hw1 : ¬ C.hasB w := by rw [hw0]; exact C.not_hasB_bL (by have := C.r_pos; omega)
  rw [C.iB_of_not hw1, C.iA_of_not C.not_hasA_yA]
  apply Subtype.ext
  change C.phiT (Sum.inr w) = Sum.inl C.yA
  rw [hw0, C.phiT_inr_last]

theorem rotP_iB {b : Fin NB} (hb : ¬ C.hasB b) (hne : b ≠ C.bL 0) :
    C.rotP (C.iB b) = C.iB (C.sB b) := by
  rw [C.rotP_eq_iff, C.alphaP_iB]
  set w := C.gB (C.sB b) with hw
  have hfw : C.fB w = b := C.fB_gB_sB b
  have hw1 : ¬ C.hasB w := by
    rintro ⟨i, hi, hi'⟩
    rw [hi', C.fB_bU] at hfw
    by_cases hi2 : i + 1 < C.h
    · exact hb ⟨i + 1, hi2, hfw.symm⟩
    · have : i + 1 = C.h := by omega
      rw [this, C.bU_h] at hfw
      exact hne hfw.symm
  have hw2 : w ≠ C.bL (C.r - 1) := by
    intro h
    rw [h, C.fB_bL_last] at hfw
    exact hb ⟨0, C.h_pos, hfw.symm⟩
  rw [C.iB_of_not hw1, C.iB_of_not hb]
  apply Subtype.ext
  change C.phiT (Sum.inr w) = Sum.inr b
  rw [C.phiT_inr_of_ne hw1 hw2, hfw]

theorem rotP_iB_bL : C.rotP (C.iB (C.bL 0)) = C.iA (C.sA (C.aL 0)) := by
  rw [C.rotP_eq_iff, C.alphaP_iA]
  set w := C.gA (C.sA (C.aL 0)) with hw
  have hfw : C.fA w = C.aL 0 := C.fA_gA_sA _
  have hw0 : w = C.aU (C.ℓ - 1) := by
    apply C.fA.injective
    rw [hfw, C.fA_aU_last]
  have hw1 : ¬ C.hasA w := by rw [hw0]; exact C.not_hasA_aU (by have := C.ℓ_pos; omega)
  rw [C.iA_of_not hw1, C.iB_of_not (C.not_hasB_bL C.r_pos)]
  apply Subtype.ext
  change C.phiT (Sum.inl w) = Sum.inr (C.bL 0)
  rw [hw0, C.phiT_inl_last]

end SeamCfg

end CutGlue

end BipolarBusemann

end
