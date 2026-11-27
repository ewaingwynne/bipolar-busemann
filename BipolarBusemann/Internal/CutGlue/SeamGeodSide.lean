/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamGeodDist
public import BipolarBusemann.Internal.CutGlue.SideSets

/-!
# The side colouring of the seam (packet CG8, part 4)

The darts of the glue coming from `A` (including the forward seam darts) are coloured `true`, those
coming from `B` (including the backward seam darts) `false`.  This is a side colouring of the seam
in the sense of `IsSideColouring` (`SeamCfg.isSideColouring_seamG`); consequently the closed sides
of the seam are `{d | side d = c ∨ side (α d) = c}`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Quiver

/-- Any side colouring identifies the closed sides of the path (without the `CutSetup`). -/
theorem mem_sideDarts_of_colouring {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) {side : Fin N → Bool}
    (hs : IsSideColouring M P side) (c : Bool) (d : Fin N) :
    d ∈ SideDarts M P c ↔ side d = c ∨ side (M.edgeInv d) = c := by
  have hL : ∀ x, x ∈ Lset M P ↔ side x = true := fun x => by
    refine ⟨lset_subset hs, fun hx => ?_⟩
    rcases lset_rset_cover hB hP x with h1 | h1
    · exact h1
    · have := rset_subset hs h1
      rw [hx] at this; exact absurd this (by decide)
  have hR : ∀ x, x ∈ Rset M P ↔ side x = false := fun x => by
    refine ⟨rset_subset hs, fun hx => ?_⟩
    rcases lset_rset_cover hB hP x with h1 | h1
    · have := lset_subset hs h1
      rw [hx] at this; exact absurd this (by decide)
    · exact h1
  cases c
  · rw [sideDarts_false_eq hB hP]
    simp only [Set.mem_ofPred_eq, hR]
  · rw [sideDarts_true_eq hB hP]
    simp only [Set.mem_ofPred_eq, hL]

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B) {N : ℕ} (e : C.Dart ≃ Fin N)

/-- The colour of a glue dart: `true` for the darts of `A`. -/
def sideD (x : C.Dart) : Bool := x.1.isLeft

theorem sideD_iA (a : Fin NA) : C.sideD (C.iA a) = decide (¬ C.hasA a) := by
  by_cases h : C.hasA a
  · obtain ⟨k, hk, rfl⟩ := h
    rw [C.iA_aL hk, C.iB_of_not (C.not_hasB_gB_bU (by omega))]
    simp [sideD, C.hasA_aL hk]
  · rw [C.iA_of_not h]; simp [sideD, h]

theorem sideD_iB (b : Fin NB) : C.sideD (C.iB b) = decide (C.hasB b) := by
  by_cases h : C.hasB b
  · obtain ⟨i, hi, rfl⟩ := h
    rw [C.iB_bU hi, C.iA_of_not (C.not_hasA_gA_aL (by omega))]
    simp [sideD, C.hasB_bU hi]
  · rw [C.iB_of_not h]; simp [sideD, h]

theorem mem_seamG {d : Fin N} :
    d ∈ C.seamG e ↔ ∃ k < C.h, d = e (C.iA (C.gA (C.aL k))) := by
  unfold seamG
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, hk, rfl⟩ := C.mem_seamA.mp ha
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, C.mem_seamA.mpr ⟨k, hk, rfl⟩, rfl⟩

theorem outerA_cases {a : Fin NA} (h : A.IsOuter a) :
    (∃ i < C.ℓ, a = C.aU i) ∨ C.hasA a := by
  have hc := (FaceShape.outer_iff_sameCycle C.oA a).mp h
  obtain ⟨n, hn, rfl⟩ := shape_mem C.shA hc
  by_cases hl : n < C.ℓ
  · exact Or.inl ⟨n, hl, rfl⟩
  · exact Or.inr ⟨n - C.ℓ, by omega, by simp only [aL]; congr 2; omega⟩

theorem outerB_cases {b : Fin NB} (h : B.IsOuter b) :
    C.hasB b ∨ ∃ j < C.r, b = C.bL j := by
  have hc := (FaceShape.outer_iff_sameCycle C.oB b).mp h
  obtain ⟨n, hn, rfl⟩ := shape_mem C.shB hc
  by_cases hl : n < C.h
  · exact Or.inl ⟨n, hl, rfl⟩
  · exact Or.inr ⟨n - C.h, by omega, by simp only [bL]; congr 2; omega⟩

theorem isOuter_eiA_iff (x : C.Dart) :
    (relabelG e C.glueMap).IsOuter (e x) ↔ C.glueMap.IsOuter x := relabelG_isOuter e C.glueMap x

theorem face_A (a : Fin NA) (ha : ¬ C.hasA a) (hx : ¬ C.glueMap.IsOuter (C.iA a)) :
    C.sideD (C.phiP (C.iA a)) = C.sideD (C.iA a) := by
  have hAo : ¬ A.IsOuter a := by
    intro ho
    rcases C.outerA_cases ho with ⟨i, hi, rfl⟩ | h
    · exact hx ((C.isOuter_iff _).mpr ⟨i, by have := C.r_pos; omega, (C.ocyc_of_lt hi).symm⟩)
    · exact ha h
  rw [C.phiP_iA_inner hAo, C.sideD_iA, C.sideD_iA]
  have : ¬ C.hasA (C.fA a) := fun h =>
    (C.isOuter_fA.not.mpr hAo) (C.outer_of_hasA h)
  simp [ha, this]

theorem face_B (b : Fin NB) (hb : ¬ C.hasB b) (hx : ¬ C.glueMap.IsOuter (C.iB b)) :
    C.sideD (C.phiP (C.iB b)) = C.sideD (C.iB b) := by
  have hBo : ¬ B.IsOuter b := by
    intro ho
    rcases C.outerB_cases ho with h | ⟨j, hj, rfl⟩
    · exact hb h
    · refine hx ((C.isOuter_iff _).mpr ⟨C.ℓ + j, by omega, ?_⟩)
      rw [C.ocyc_of_ge (by omega), Nat.add_sub_cancel_left]
  rw [C.phiP_iB_inner hBo, C.sideD_iB, C.sideD_iB]
  have : ¬ C.hasB (C.fB b) := fun h =>
    (C.isOuter_fB.not.mpr hBo) (C.outer_of_hasB h)
  simp [hb, this]

theorem isSideColouring_seamG :
    IsSideColouring (relabelG e C.glueMap) (C.seamG e) (fun d => C.sideD (e.symm d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- upper-left darts and the seam are on the left
    intro d hd
    obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.symm_apply_apply]
    rcases hd with ⟨-, ht, ho⟩ | hd
    · have ht' : C.glueMap.tail x := by simpa [relabelG] using ht
      obtain ⟨n, hn, rfl⟩ := (C.isOuter_iff x).mp ((C.isOuter_eiA_iff e x).mp ho)
      by_cases hl : n < C.ℓ
      · rw [C.ocyc_of_lt hl, C.sideD_iA]; simp [C.not_hasA_aU hl]
      · exact absurd ht' (C.not_tail_ocyc_ge hl hn)
    · obtain ⟨k, hk, hx⟩ := (C.mem_seamG e).mp hd
      rw [e.injective hx, C.sideD_iA]; simp [C.not_hasA_gA_aL hk]
  · -- lower-right darts and the reversed seam are on the right
    intro d hd
    obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.symm_apply_apply]
    rcases hd with ⟨-, ht, ho⟩ | hd
    · have ht' : ¬ C.glueMap.tail x := by simpa [relabelG] using ht
      obtain ⟨n, hn, rfl⟩ := (C.isOuter_iff x).mp ((C.isOuter_eiA_iff e x).mp ho)
      by_cases hl : n < C.ℓ
      · exact absurd (C.tail_ocyc_lt hl) ht'
      · rw [C.ocyc_of_ge hl, C.sideD_iB]; simp [C.not_hasB_bL (k := n - C.ℓ) (by omega)]
    · rw [relabelG_edgeInv] at hd
      obtain ⟨k, hk, hx⟩ := (C.mem_seamG e).mp hd
      have hx' : C.alphaP x = C.iA (C.gA (C.aL k)) := e.injective hx
      have : x = C.iA (C.aL k) := by
        have := congrArg C.alphaP hx'
        rwa [C.alphaP_alphaP, C.alphaP_iA, C.gA_gA] at this
      rw [this, C.iA_aL hk, C.sideD_iB]
      simp [C.not_hasB_gB_bU (by omega : C.h - 1 - k < C.h)]
  · -- faces
    intro d hd
    obtain ⟨x, rfl⟩ := e.surjective d
    have hx : ¬ C.glueMap.IsOuter x := fun h => hd ((C.isOuter_eiA_iff e x).mpr h)
    rw [relabelG_faceSucc]
    simp only [Equiv.symm_apply_apply]
    rw [C.glueMap_faceSucc]
    rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : C.hasA a
      · obtain ⟨k, hk, rfl⟩ := ha
        rw [C.iA_aL hk] at hx ⊢
        exact C.face_B _ (C.not_hasB_gB_bU (by omega)) hx
      · exact C.face_A a ha hx
    · by_cases hb : C.hasB b
      · obtain ⟨i, hi, rfl⟩ := hb
        rw [C.iB_bU hi] at hx ⊢
        exact C.face_A _ (C.not_hasA_gA_aL (by omega)) hx
      · exact C.face_B b hb hx
  · -- the edge involution off the seam
    intro d hd
    obtain ⟨x, rfl⟩ := e.surjective d
    rw [relabelG_edgeInv]
    simp only [Equiv.symm_apply_apply]
    have h1 : e x ∉ C.seamG e := fun h => hd (Or.inl h)
    have h2 : e (C.glueMap.toCombinatorialMap.edgeInv x) ∉ C.seamG e := fun h => hd (by
      rw [relabelG_edgeInv]; exact Or.inr h)
    rw [C.glueMap_edgeInv] at h2 ⊢
    rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : C.hasA a
      · obtain ⟨k, hk, rfl⟩ := ha
        exact absurd ((C.mem_seamG e).mpr ⟨k, hk, by rw [C.alphaP_iA]⟩) h2
      · rw [C.alphaP_iA, C.sideD_iA, C.sideD_iA]
        by_cases hg : C.hasA (C.gA a)
        · obtain ⟨k, hk, hk'⟩ := hg
          have : a = C.gA (C.aL k) := by rw [← hk', C.gA_gA]
          exact absurd ((C.mem_seamG e).mpr ⟨k, hk, by rw [this]⟩) h1
        · simp [ha, hg]
    · by_cases hb : C.hasB b
      · obtain ⟨i, hi, rfl⟩ := hb
        rw [C.iB_bU hi] at h1
        exact absurd ((C.mem_seamG e).mpr ⟨_, by omega, rfl⟩) h1
      · rw [C.alphaP_iB, C.sideD_iB, C.sideD_iB]
        by_cases hg : C.hasB (C.gB b)
        · obtain ⟨i, hi, hi'⟩ := hg
          have : b = C.gB (C.bU i) := by rw [← hi', C.gB_gB]
          rw [this, C.alphaP_iB, C.gB_gB, C.iB_bU hi] at h2
          exact absurd ((C.mem_seamG e).mpr ⟨_, by omega, rfl⟩) h2
        · simp [hb, hg]

end SeamCfg

end CutGlue

end BipolarBusemann

end
