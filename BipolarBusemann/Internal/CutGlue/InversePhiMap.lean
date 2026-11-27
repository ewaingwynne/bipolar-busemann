/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InversePhi

/-!
# The dart bijection of `glue ∘ cut` (packet CG9b, part 3)

Abstract form: let `ι₁ : Fin NA ↪ Fin N` and `ι₂ : Fin NB ↪ Fin N` commute with the edge involutions,
cover `Fin N`, meet exactly in the darts of the seam list `P` and their reverses, and let the forward
and backward boundary data of a `SeamCfg C` be mapped onto `P` (`C.seamA.map ι₁ = P`,
`C.seamB.map ι₂ = P`).  Then `phiMap C ι₁ ι₂` (the glue dart `iA a ↦ ι₁ a`, `iB b ↦ ι₂ b`) is a
well-defined bijection `C.Dart ≃ Fin N` commuting with the edge involution.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open Function

namespace SeamCfg

variable {NA NB N : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B) {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)}
  {ι₁ : Fin NA ↪ Fin N} {ι₂ : Fin NB ↪ Fin N}

section Abstract

variable (hA : C.seamA.map ι₁ = P) (hB : C.seamB.map ι₂ = P)
  (hα₁ : ∀ d, ι₁ (A.edgeInv d) = M.edgeInv (ι₁ d))
  (hα₂ : ∀ d, ι₂ (B.edgeInv d) = M.edgeInv (ι₂ d))

include hA hB

theorem seam_pointwise {k : ℕ} (hk : k < C.h) :
    ι₁ (C.gA (C.aL k)) = ι₂ (C.bU (C.h - 1 - k)) := by
  have h1 := hA.trans hB.symm
  have h2 := congrArg (fun l => l[C.h - 1 - k]?) h1
  simp only [seamA, seamB, List.getElem?_map, List.getElem?_range (show C.h - 1 - k < C.h by omega),
    Option.map_some, Option.some.injEq] at h2
  rw [show C.h - 1 - (C.h - 1 - k) = k by omega] at h2
  exact h2

omit hB in
theorem mem_P_iff_A (d : Fin N) : d ∈ P ↔ ∃ k < C.h, d = ι₁ (C.gA (C.aL k)) := by
  rw [← hA, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, hk, rfl⟩ := C.mem_seamA.mp ha
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, C.mem_seamA.mpr ⟨k, hk, rfl⟩, rfl⟩

include hα₁ hα₂

theorem seam_pointwise' {k : ℕ} (hk : k < C.h) :
    ι₁ (C.aL k) = ι₂ (C.gB (C.bU (C.h - 1 - k))) := by
  have := C.seam_pointwise hA hB hk
  rw [← C.gA_gA (C.aL k), hα₁, this, ← hα₂]

theorem phiE_canon (x : Fin NA ⊕ Fin NB) :
    Sum.elim ι₁ ι₂ (C.canon x) = Sum.elim ι₁ ι₂ x := by
  rcases x with a | b
  · by_cases ha : C.hasA a
    · obtain ⟨k, hk, rfl⟩ := ha
      rw [canon_inl, C.canA_aL hk]
      exact (C.seam_pointwise' hA hB hα₁ hα₂ hk).symm
    · rw [canon_inl, C.canA_of_not ha]
  · by_cases hb : C.hasB b
    · obtain ⟨i, hi, rfl⟩ := hb
      rw [canon_inr, C.canB_bU hi]
      have := C.seam_pointwise hA hB (show C.h - 1 - i < C.h by omega)
      rw [show C.h - 1 - (C.h - 1 - i) = i by omega] at this
      exact this
    · rw [canon_inr, C.canB_of_not hb]

omit hα₁ hα₂ hA in
theorem mem_P_iff_B (d : Fin N) : d ∈ P ↔ ∃ i < C.h, d = ι₂ (C.bU i) := by
  rw [← hB, List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, rfl⟩ := C.mem_seamB.mp hb
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, C.mem_seamB.mpr ⟨i, hi, rfl⟩, rfl⟩

/-- The dart map of the glue: `iA a ↦ ι₁ a` and `iB b ↦ ι₂ b`. -/
def phiMap (ι₁ : Fin NA ↪ Fin N) (ι₂ : Fin NB ↪ Fin N) (x : C.Dart) : Fin N :=
  Sum.elim ι₁ ι₂ x.1

omit hA hB hα₁ hα₂ in
theorem phiMap_eq (ι₁ : Fin NA ↪ Fin N) (ι₂ : Fin NB ↪ Fin N) (x : C.Dart) :
    C.phiMap ι₁ ι₂ x = Sum.elim ι₁ ι₂ x.1 := rfl

theorem phiMap_iA (a : Fin NA) : C.phiMap ι₁ ι₂ (C.iA a) = ι₁ a := by
  rw [phiMap_eq, iA_val, ← canon_inl, C.phiE_canon hA hB hα₁ hα₂ (Sum.inl a)]; rfl

theorem phiMap_iB (b : Fin NB) : C.phiMap ι₁ ι₂ (C.iB b) = ι₂ b := by
  rw [phiMap_eq, iB_val, ← canon_inr, C.phiE_canon hA hB hα₁ hα₂ (Sum.inr b)]; rfl

theorem phiMap_alphaP (x : C.Dart) :
    C.phiMap ι₁ ι₂ (C.alphaP x) = M.edgeInv (C.phiMap ι₁ ι₂ x) := by
  rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [C.alphaP_iA, C.phiMap_iA hA hB hα₁ hα₂, C.phiMap_iA hA hB hα₁ hα₂, hα₁]
  · rw [C.alphaP_iB, C.phiMap_iB hA hB hα₁ hα₂, C.phiMap_iB hA hB hα₁ hα₂, hα₂]

theorem phiMap_injective
    (hinter : ∀ d, d ∈ Set.range ι₁ → d ∈ Set.range ι₂ → d ∈ P ∨ M.edgeInv d ∈ P) :
    Function.Injective (C.phiMap ι₁ ι₂) := by
  have key : ∀ (a : Fin NA) (b : Fin NB), ι₁ a = ι₂ b → C.iA a = C.iB b := by
    intro a b hab
    rcases hinter (ι₁ a) ⟨a, rfl⟩ ⟨b, hab.symm⟩ with hd | hd
    · obtain ⟨k, hk, hk'⟩ := (C.mem_P_iff_A hA _).mp hd
      have ha : a = C.gA (C.aL k) := ι₁.injective hk'
      have hb : b = C.bU (C.h - 1 - k) := by
        apply ι₂.injective
        rw [← hab, hk', C.seam_pointwise hA hB hk]
      rw [ha, hb, C.iB_bU (by omega), show C.h - 1 - (C.h - 1 - k) = k by omega]
    · obtain ⟨k, hk, hk'⟩ := (C.mem_P_iff_A hA _).mp hd
      have hk'' : ι₁ (C.gA a) = ι₁ (C.gA (C.aL k)) := by rw [hα₁, ← hk']
      have ha : a = C.aL k := C.gA.injective (ι₁.injective hk'')
      have hb2 : ι₂ (C.gB b) = ι₂ (C.bU (C.h - 1 - k)) := by
        rw [← C.seam_pointwise hA hB hk, ← hk'']
        exact (hα₂ b).trans (by rw [← hab]; exact (hα₁ a).symm)
      have hb : b = C.gB (C.bU (C.h - 1 - k)) := C.gB.injective (by
        rw [C.gB_gB]; exact ι₂.injective hb2)
      rw [ha, hb, C.iA_aL hk]
  intro x y hxy
  rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases C.dart_cases y with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · rw [C.phiMap_iA hA hB hα₁ hα₂, C.phiMap_iA hA hB hα₁ hα₂] at hxy
    rw [ι₁.injective hxy]
  · rw [C.phiMap_iA hA hB hα₁ hα₂, C.phiMap_iB hA hB hα₁ hα₂] at hxy
    exact key _ _ hxy
  · rw [C.phiMap_iB hA hB hα₁ hα₂, C.phiMap_iA hA hB hα₁ hα₂] at hxy
    exact (key _ _ hxy.symm).symm
  · rw [C.phiMap_iB hA hB hα₁ hα₂, C.phiMap_iB hA hB hα₁ hα₂] at hxy
    rw [ι₂.injective hxy]

theorem phiMap_surjective (hcover : ∀ d : Fin N, d ∈ Set.range ι₁ ∨ d ∈ Set.range ι₂) :
    Function.Surjective (C.phiMap ι₁ ι₂) := by
  intro d
  rcases hcover d with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨C.iA a, C.phiMap_iA hA hB hα₁ hα₂ a⟩
  · exact ⟨C.iB b, C.phiMap_iB hA hB hα₁ hα₂ b⟩

/-- The dart bijection of the glue. -/
def phiEquiv (hinter : ∀ d, d ∈ Set.range ι₁ → d ∈ Set.range ι₂ → d ∈ P ∨ M.edgeInv d ∈ P)
    (hcover : ∀ d : Fin N, d ∈ Set.range ι₁ ∨ d ∈ Set.range ι₂) : C.Dart ≃ Fin N :=
  Equiv.ofBijective (C.phiMap ι₁ ι₂)
    ⟨C.phiMap_injective hA hB hα₁ hα₂ hinter, C.phiMap_surjective hA hB hα₁ hα₂ hcover⟩

end Abstract

end SeamCfg

end CutGlue

end BipolarBusemann

end
