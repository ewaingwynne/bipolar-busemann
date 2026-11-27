/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamDef

/-!
# The glue of two maps along a seam (packet CG7, part 3): the permutations

The edge involution `alphaP`, the face permutation `phiP` and the rotation `rotP = alphaP * phiP⁻¹`
of the glue on the dart type `SeamCfg.Dart`.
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

instance : Fintype C.Dart := Fintype.ofFinite _

theorem gA_gA (a : Fin NA) : C.gA (C.gA a) = a := A.toCombinatorialMap.edgeInv_invol a

theorem gB_gB (b : Fin NB) : C.gB (C.gB b) = b := B.toCombinatorialMap.edgeInv_invol b

theorem gA_ne (a : Fin NA) : C.gA a ≠ a := A.toCombinatorialMap.edgeInv_ne a

theorem gB_ne (b : Fin NB) : C.gB b ≠ b := B.toCombinatorialMap.edgeInv_ne b

/-! ### Raw maps on `Fin NA ⊕ Fin NB` -/

/-- The edge involution before canonicalization. -/
def rawAlpha : Fin NA ⊕ Fin NB → Fin NA ⊕ Fin NB
  | Sum.inl a => Sum.inl (C.gA a)
  | Sum.inr b => Sum.inr (C.gB b)

/-- The edge involution of the glue, on `Fin NA ⊕ Fin NB`. -/
def alphaT (x : Fin NA ⊕ Fin NB) : Fin NA ⊕ Fin NB := C.canon (C.rawAlpha x)

/-- The face permutation before canonicalization: the faces of `A` and `B`, except that the outer
cycle is the forward run of `A` followed by the backward run of `B`. -/
def rawPhi : Fin NA ⊕ Fin NB → Fin NA ⊕ Fin NB
  | Sum.inl a => if a = C.aU (C.ℓ - 1) then Sum.inr (C.fB (C.bU (C.h - 1))) else Sum.inl (C.fA a)
  | Sum.inr b => if b = C.bL (C.r - 1) then Sum.inl (C.fA (C.aL (C.h - 1))) else Sum.inr (C.fB b)

/-- The face permutation of the glue, on `Fin NA ⊕ Fin NB`. -/
def phiT (x : Fin NA ⊕ Fin NB) : Fin NA ⊕ Fin NB := C.canon (C.rawPhi x)

theorem fA_aU_last : C.fA (C.aU (C.ℓ - 1)) = C.aL 0 := by
  rw [C.fA_aU, Nat.sub_add_cancel C.ℓ_pos, C.aU_ℓ]

theorem fB_bU_last : C.fB (C.bU (C.h - 1)) = C.bL 0 := by
  rw [C.fB_bU, Nat.sub_add_cancel C.h_pos, C.bU_h]

theorem fA_aL_last : C.fA (C.aL (C.h - 1)) = C.yA := by
  rw [C.fA_aL, Nat.sub_add_cancel C.h_pos, C.aL_h]

theorem fB_bL_last : C.fB (C.bL (C.r - 1)) = C.yB := by
  rw [C.fB_bL, Nat.sub_add_cancel C.r_pos, C.bL_r]

theorem not_hasA_yA : ¬ C.hasA C.yA := by
  rintro ⟨k, hk, hk'⟩
  exact C.aU_ne_aL C.ℓ_pos hk hk'

theorem not_hasB_bL {k : ℕ} (hk : k < C.r) : ¬ C.hasB (C.bL k) := by
  rintro ⟨i, hi, hi'⟩
  exact C.bU_ne_bL hi hk hi'.symm

theorem not_hasA_aU {i : ℕ} (hi : i < C.ℓ) : ¬ C.hasA (C.aU i) := by
  rintro ⟨k, hk, hk'⟩
  exact C.aU_ne_aL hi hk hk'

theorem hasA_fA {a : Fin NA} (ha : C.hasA (C.fA a)) : C.hasA a ∨ a = C.aU (C.ℓ - 1) := by
  obtain ⟨k, hk, hk'⟩ := ha
  rcases k with _ | k
  · right
    apply C.fA.injective
    rw [C.fA_aU_last, hk']
  · left
    refine ⟨k, by omega, ?_⟩
    apply C.fA.injective
    rw [hk', C.fA_aL]

theorem hasB_fB {b : Fin NB} (hb : C.hasB (C.fB b)) : C.hasB b ∨ b = C.bL (C.r - 1) := by
  obtain ⟨i, hi, hi'⟩ := hb
  rcases i with _ | i
  · right
    apply C.fB.injective
    rw [C.fB_bL_last, hi']; rfl
  · left
    refine ⟨i, by omega, ?_⟩
    apply C.fB.injective
    rw [hi', C.fB_bU]

/-! ### The edge involution -/

theorem alphaT_alphaT {x : Fin NA ⊕ Fin NB} (hx : C.canon x = x) :
    C.alphaT (C.alphaT x) = x := by
  rcases x with a | b
  · have ha := C.not_hasA_of_valid hx
    by_cases h2 : C.hasA (C.gA a)
    · obtain ⟨k, hk, hk'⟩ := h2
      have e1 : C.alphaT (Sum.inl a) = Sum.inr (C.gB (C.bU (C.h - 1 - k))) := by
        simp only [alphaT, rawAlpha, canon_inl, hk', C.canA_aL hk]
      have e2 : a = C.gA (C.aL k) := by rw [← hk', C.gA_gA]
      rw [e1]
      simp only [alphaT, rawAlpha, C.gB_gB, canon_inr, C.canB_bU (show C.h - 1 - k < C.h by omega)]
      rw [show C.h - 1 - (C.h - 1 - k) = k by omega, e2]
    · have e1 : C.alphaT (Sum.inl a) = Sum.inl (C.gA a) := by
        simp only [alphaT, rawAlpha, canon_inl, C.canA_of_not h2]
      rw [e1]
      simp only [alphaT, rawAlpha, C.gA_gA, canon_inl, C.canA_of_not ha]
  · have hb := C.not_hasB_of_valid hx
    by_cases h2 : C.hasB (C.gB b)
    · obtain ⟨i, hi, hi'⟩ := h2
      have e1 : C.alphaT (Sum.inr b) = Sum.inl (C.gA (C.aL (C.h - 1 - i))) := by
        simp only [alphaT, rawAlpha, canon_inr, hi', C.canB_bU hi]
      have e2 : b = C.gB (C.bU i) := by rw [← hi', C.gB_gB]
      rw [e1]
      simp only [alphaT, rawAlpha, C.gA_gA, canon_inl, C.canA_aL (show C.h - 1 - i < C.h by omega)]
      rw [show C.h - 1 - (C.h - 1 - i) = i by omega, e2]
    · have e1 : C.alphaT (Sum.inr b) = Sum.inr (C.gB b) := by
        simp only [alphaT, rawAlpha, canon_inr, C.canB_of_not h2]
      rw [e1]
      simp only [alphaT, rawAlpha, C.gB_gB, canon_inr, C.canB_of_not hb]

theorem alphaT_ne {x : Fin NA ⊕ Fin NB} (hx : C.canon x = x) : C.alphaT x ≠ x := by
  rcases x with a | b
  · intro h
    by_cases h2 : C.hasA (C.gA a)
    · obtain ⟨k, hk, hk'⟩ := h2
      simp only [alphaT, rawAlpha, canon_inl, hk', C.canA_aL hk] at h
      cases h
    · simp only [alphaT, rawAlpha, canon_inl, C.canA_of_not h2, Sum.inl.injEq] at h
      exact C.gA_ne a h
  · intro h
    by_cases h2 : C.hasB (C.gB b)
    · obtain ⟨i, hi, hi'⟩ := h2
      simp only [alphaT, rawAlpha, canon_inr, hi', C.canB_bU hi] at h
      cases h
    · simp only [alphaT, rawAlpha, canon_inr, C.canB_of_not h2, Sum.inr.injEq] at h
      exact C.gB_ne b h

/-- The edge involution of the glue as a map on the glue darts. -/
def alphaD (x : C.Dart) : C.Dart := ⟨C.alphaT x.1, C.canon_canon _⟩

theorem alphaD_alphaD (x : C.Dart) : C.alphaD (C.alphaD x) = x :=
  Subtype.ext (C.alphaT_alphaT x.2)

theorem alphaD_ne (x : C.Dart) : C.alphaD x ≠ x := fun h => C.alphaT_ne x.2 (congrArg Subtype.val h)

/-- The edge involution of the glue. -/
def alphaP : Equiv.Perm C.Dart :=
  Function.Involutive.toPerm C.alphaD C.alphaD_alphaD

@[simp] theorem alphaP_apply (x : C.Dart) : C.alphaP x = C.alphaD x := rfl

/-! ### The face permutation -/

theorem rawPhi_inl_last : C.rawPhi (Sum.inl (C.aU (C.ℓ - 1))) = Sum.inr (C.bL 0) := by
  simp [rawPhi, C.fB_bU_last]

theorem phiT_inl_last : C.phiT (Sum.inl (C.aU (C.ℓ - 1))) = Sum.inr (C.bL 0) := by
  rw [phiT, C.rawPhi_inl_last, canon_inr, C.canB_of_not (C.not_hasB_bL C.r_pos)]

theorem phiT_inl_of_ne {a : Fin NA} (ha : ¬ C.hasA a) (hne : a ≠ C.aU (C.ℓ - 1)) :
    C.phiT (Sum.inl a) = Sum.inl (C.fA a) := by
  have h2 : ¬ C.hasA (C.fA a) := fun h => by
    rcases C.hasA_fA h with h | h
    · exact ha h
    · exact hne h
  simp only [phiT, rawPhi, hne, ite_false, canon_inl, C.canA_of_not h2]

theorem phiT_inr_last : C.phiT (Sum.inr (C.bL (C.r - 1))) = Sum.inl C.yA := by
  have : C.rawPhi (Sum.inr (C.bL (C.r - 1))) = Sum.inl C.yA := by
    simp [rawPhi, C.fA_aL_last]
  rw [phiT, this, canon_inl, C.canA_of_not C.not_hasA_yA]

theorem phiT_inr_of_ne {b : Fin NB} (hb : ¬ C.hasB b) (hne : b ≠ C.bL (C.r - 1)) :
    C.phiT (Sum.inr b) = Sum.inr (C.fB b) := by
  have h2 : ¬ C.hasB (C.fB b) := fun h => by
    rcases C.hasB_fB h with h | h
    · exact hb h
    · exact hne h
  simp only [phiT, rawPhi, hne, ite_false, canon_inr, C.canB_of_not h2]

theorem phiT_inl_ne_inr {a : Fin NA} {b : Fin NB} (ha : ¬ C.hasA a) (hb : ¬ C.hasB b) :
    C.phiT (Sum.inl a) ≠ C.phiT (Sum.inr b) := by
  intro hxy
  by_cases h1 : a = C.aU (C.ℓ - 1) <;> by_cases h2 : b = C.bL (C.r - 1)
  · subst h1; subst h2
    rw [C.phiT_inl_last, C.phiT_inr_last] at hxy
    cases hxy
  · subst h1
    rw [C.phiT_inl_last, C.phiT_inr_of_ne hb h2, Sum.inr.injEq] at hxy
    apply hb
    refine ⟨C.h - 1, by have := C.h_pos; omega, ?_⟩
    apply C.fB.injective
    rw [C.fB_bU_last, hxy]
  · subst h2
    rw [C.phiT_inl_of_ne ha h1, C.phiT_inr_last, Sum.inl.injEq] at hxy
    apply ha
    refine ⟨C.h - 1, by have := C.h_pos; omega, ?_⟩
    apply C.fA.injective
    rw [C.fA_aL_last, hxy]
  · rw [C.phiT_inl_of_ne ha h1, C.phiT_inr_of_ne hb h2] at hxy
    cases hxy

theorem phiT_injOn {x y : Fin NA ⊕ Fin NB} (hx : C.canon x = x) (hy : C.canon y = y)
    (hxy : C.phiT x = C.phiT y) : x = y := by
  rcases x with a | b <;> rcases y with a' | b'
  · have ha := C.not_hasA_of_valid hx
    have ha' := C.not_hasA_of_valid hy
    by_cases h1 : a = C.aU (C.ℓ - 1) <;> by_cases h2 : a' = C.aU (C.ℓ - 1)
    · rw [h1, h2]
    · subst h1
      rw [C.phiT_inl_last, C.phiT_inl_of_ne ha' h2] at hxy
      cases hxy
    · subst h2
      rw [C.phiT_inl_last, C.phiT_inl_of_ne ha h1] at hxy
      cases hxy
    · rw [C.phiT_inl_of_ne ha h1, C.phiT_inl_of_ne ha' h2, Sum.inl.injEq] at hxy
      rw [C.fA.injective hxy]
  · exact absurd hxy (C.phiT_inl_ne_inr (C.not_hasA_of_valid hx) (C.not_hasB_of_valid hy))
  · exact absurd hxy.symm (C.phiT_inl_ne_inr (C.not_hasA_of_valid hy) (C.not_hasB_of_valid hx))
  · have hb := C.not_hasB_of_valid hx
    have hb' := C.not_hasB_of_valid hy
    by_cases h1 : b = C.bL (C.r - 1) <;> by_cases h2 : b' = C.bL (C.r - 1)
    · rw [h1, h2]
    · subst h1
      rw [C.phiT_inr_last, C.phiT_inr_of_ne hb' h2] at hxy
      cases hxy
    · subst h2
      rw [C.phiT_inr_last, C.phiT_inr_of_ne hb h1] at hxy
      cases hxy
    · rw [C.phiT_inr_of_ne hb h1, C.phiT_inr_of_ne hb' h2, Sum.inr.injEq] at hxy
      rw [C.fB.injective hxy]

/-- The face permutation of the glue as a map on the glue darts. -/
def phiD (x : C.Dart) : C.Dart := ⟨C.phiT x.1, C.canon_canon _⟩

theorem phiD_injective : Function.Injective C.phiD := fun x y h =>
  Subtype.ext (C.phiT_injOn x.2 y.2 (congrArg Subtype.val h))

/-- The face permutation of the glue. -/
def phiP : Equiv.Perm C.Dart :=
  Equiv.ofBijective C.phiD ⟨C.phiD_injective, Finite.injective_iff_surjective.mp C.phiD_injective⟩

@[simp] theorem phiP_apply (x : C.Dart) : C.phiP x = C.phiD x := rfl

end SeamCfg

end CutGlue

end BipolarBusemann

end
