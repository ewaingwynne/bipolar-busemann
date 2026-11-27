/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamGeodLeft

/-!
# The two sides of the glue seam (packet CG9, part 1)

For the seam `seamG e` of the relabelled glue the closed left side `SideDarts _ _ true` is the image
of the darts of `A` (`SeamCfg.range_embA_eq`), and the closed right side `SideDarts _ _ false` is the
image of the darts of `B` (`SeamCfg.range_embB_eq`).  The reversed seam darts are the marked
outer darts of the two pieces (`SeamCfg.mark_A`, `SeamCfg.mark_B`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Quiver

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B) {N : ℕ} (e : C.Dart ≃ Fin N)

theorem exists_iA_of_side {x : C.Dart} (h : C.sideD x = true) : ∃ a, C.iA a = x := by
  rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨a, rfl⟩
  · rw [C.sideD_iB] at h
    obtain ⟨i, hi, rfl⟩ : C.hasB b := by simpa using h
    exact ⟨_, (C.iB_bU hi).symm⟩

theorem exists_iB_of_side {x : C.Dart} (h : C.sideD x = false) : ∃ b, C.iB b = x := by
  rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [C.sideD_iA] at h
    obtain ⟨k, hk, rfl⟩ : C.hasA a := by simpa using h
    exact ⟨_, (C.iA_aL hk).symm⟩
  · exact ⟨b, rfl⟩

theorem exists_iA_iff (x : C.Dart) :
    (∃ a, C.iA a = x) ↔ (C.sideD x = true ∨ C.sideD (C.alphaP x) = true) := by
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : C.hasA a
    · obtain ⟨k, hk, rfl⟩ := ha
      right; rw [C.alphaP_iA, C.sideD_iA]; simp [C.not_hasA_gA_aL hk]
    · left; rw [C.sideD_iA]; simp [ha]
  · rintro (h | h)
    · exact C.exists_iA_of_side h
    · obtain ⟨a, ha⟩ := C.exists_iA_of_side h
      refine ⟨C.gA a, ?_⟩
      rw [← C.alphaP_iA, ha, C.alphaP_alphaP]

theorem exists_iB_iff (x : C.Dart) :
    (∃ b, C.iB b = x) ↔ (C.sideD x = false ∨ C.sideD (C.alphaP x) = false) := by
  constructor
  · rintro ⟨b, rfl⟩
    by_cases hb : C.hasB b
    · obtain ⟨i, hi, rfl⟩ := hb
      right; rw [C.alphaP_iB, C.sideD_iB]; simp [C.not_hasB_gB_bU hi]
    · left; rw [C.sideD_iB]; simp [hb]
  · rintro (h | h)
    · exact C.exists_iB_of_side h
    · obtain ⟨b, hb⟩ := C.exists_iB_of_side h
      refine ⟨C.gB b, ?_⟩
      rw [← C.alphaP_iB, hb, C.alphaP_alphaP]

theorem range_embA_eq (hSS : IsSSPath (relabelG e C.glueMap) (C.seamG e))
    (hBG : IsBipolar (relabelG e C.glueMap)) :
    Set.range (C.embA e) = SideDarts (relabelG e C.glueMap) (C.seamG e) true := by
  ext d
  obtain ⟨x, rfl⟩ := e.surjective d
  rw [mem_sideDarts_of_colouring hBG hSS (C.isSideColouring_seamG e) true, relabelG_edgeInv]
  simp only [Equiv.symm_apply_apply]
  rw [C.glueMap_edgeInv]
  constructor
  · rintro ⟨a, ha⟩
    have : C.iA a = x := e.injective ha
    exact (C.exists_iA_iff x).mp ⟨a, this⟩
  · intro h
    obtain ⟨a, ha⟩ := (C.exists_iA_iff x).mpr h
    exact ⟨a, congrArg e ha⟩

theorem range_embB_eq (hSS : IsSSPath (relabelG e C.glueMap) (C.seamG e))
    (hBG : IsBipolar (relabelG e C.glueMap)) :
    Set.range (C.embB e) = SideDarts (relabelG e C.glueMap) (C.seamG e) false := by
  ext d
  obtain ⟨x, rfl⟩ := e.surjective d
  rw [mem_sideDarts_of_colouring hBG hSS (C.isSideColouring_seamG e) false, relabelG_edgeInv]
  simp only [Equiv.symm_apply_apply]
  rw [C.glueMap_edgeInv]
  constructor
  · rintro ⟨a, ha⟩
    have : C.iB a = x := e.injective ha
    exact (C.exists_iB_iff x).mp ⟨a, this⟩
  · intro h
    obtain ⟨a, ha⟩ := (C.exists_iB_iff x).mpr h
    exact ⟨a, congrArg e ha⟩

theorem mark_A : ∀ d ∈ C.seamG e, ∃ d', C.embA e d' = (relabelG e C.glueMap).edgeInv d ∧
    A.IsOuter d' := by
  intro d hd
  obtain ⟨k, hk, rfl⟩ := (C.mem_seamG e).mp hd
  refine ⟨C.aL k, ?_, C.outer_of_hasA (C.hasA_aL hk)⟩
  change e (C.iA (C.aL k)) = _
  rw [relabelG_edgeInv]
  change e (C.iA (C.aL k)) = e (C.alphaP (C.iA (C.gA (C.aL k))))
  rw [C.alphaP_iA, C.gA_gA]

theorem mark_B : ∀ d ∈ C.seamG e, ∃ d', C.embB e d' = d ∧ B.IsOuter d' := by
  intro d hd
  obtain ⟨k, hk, rfl⟩ := (C.mem_seamG e).mp hd
  refine ⟨C.bU (C.h - 1 - k), ?_, C.outer_of_hasB (C.hasB_bU (by omega))⟩
  change e (C.iB (C.bU (C.h - 1 - k))) = _
  rw [C.iB_bU (by omega), show C.h - 1 - (C.h - 1 - k) = k by omega]

end SeamCfg

end CutGlue

end BipolarBusemann

end
