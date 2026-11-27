/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Internal.Maps.FaceShape
public import BipolarBusemann.Internal.CutGlue.SeamIter

/-!
# The glue of two maps along a seam (packet CG7, part 2): the dart type and the face permutation

Let `A` and `B` be maps without missing edges, whose external faces have the following shape: the
`faceSucc`-cycle of the marked dart `yA` of `A` is a forward run of length `ℓ` (the upper-left run
`UL`) followed by a backward run of length `h` (the lower-right run `LR`, the right boundary of `A`);
the cycle of `yB` in `B` is a forward run of length `h` (the left boundary of `B`) followed by a
backward run of length `r`.  The glue of `A` (on the left) and `B` (on the right) along the seam of
length `h` has the darts of `A` which are not on its right boundary (`LR`) together with the darts of
`B` which are not on its left boundary: the seam edge `i` has the forward dart of `A` and the
backward dart of `B`.

All structure is defined on the total type `X = Fin NA ⊕ Fin NB` through the canonicalization
`canon`, which sends the right-boundary darts of `A` to the corresponding (backward) seam darts of `B`
and the left-boundary darts of `B` to the corresponding (forward) seam darts of `A`.  The glue
darts are the fixed points of `canon`.  The face permutation of the glue is the face permutation of
`A` and `B` on the inner darts, and a single outer cycle `UL(A) ++ LR(B)`; the rotation is
`edgeInv * faceSucc⁻¹`.  (The idea follows DLQG1 `PlanarPathGlue`, with a closed formula for the
face permutation instead of `List.formPerm`.)
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function

/-- The data of a seam: external-face shapes of `A` and `B` (see the module docstring). -/
structure SeamCfg {NA NB : ℕ} (A : DirectedMapWithMissing (Fin NA))
    (B : DirectedMapWithMissing (Fin NB)) where
  yA : Fin NA
  yB : Fin NB
  ℓ : ℕ
  h : ℕ
  r : ℕ
  nmA : ∀ d, ¬ A.missing d
  nmB : ∀ d, ¬ B.missing d
  shA : Shape A.toCombinatorialMap.faceSucc A.tail yA ℓ h
  shB : Shape B.toCombinatorialMap.faceSucc B.tail yB h r
  oA : A.IsOuter yA
  oB : B.IsOuter yB
  acA : A.IsAcyclic
  acB : B.IsAcyclic
  plA : A.toCombinatorialMap.IsPlanar
  plB : B.toCombinatorialMap.IsPlanar
  srcA : FaceShape.IsSrc A (dartTailVertex A yA)
  uSrcA : ∀ w, FaceShape.IsSrc A w → w = dartTailVertex A yA
  snkA : FaceShape.IsSnk A (dartTailVertex A (A.toCombinatorialMap.faceSucc^[ℓ] yA))
  uSnkA : ∀ w, FaceShape.IsSnk A w →
    w = dartTailVertex A (A.toCombinatorialMap.faceSucc^[ℓ] yA)
  srcB : FaceShape.IsSrc B (dartTailVertex B yB)
  uSrcB : ∀ w, FaceShape.IsSrc B w → w = dartTailVertex B yB
  snkB : FaceShape.IsSnk B (dartTailVertex B (B.toCombinatorialMap.faceSucc^[h] yB))
  uSnkB : ∀ w, FaceShape.IsSnk B w →
    w = dartTailVertex B (B.toCombinatorialMap.faceSucc^[h] yB)

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

/-- The face permutation of `A`. -/
abbrev fA (_C : SeamCfg A B) : Equiv.Perm (Fin NA) := A.toCombinatorialMap.faceSucc
/-- The face permutation of `B`. -/
abbrev fB (_C : SeamCfg A B) : Equiv.Perm (Fin NB) := B.toCombinatorialMap.faceSucc
/-- The edge involution of `A`. -/
abbrev gA (_C : SeamCfg A B) : Equiv.Perm (Fin NA) := A.toCombinatorialMap.edgeInv
/-- The edge involution of `B`. -/
abbrev gB (_C : SeamCfg A B) : Equiv.Perm (Fin NB) := B.toCombinatorialMap.edgeInv

/-- The `i`-th dart of the forward run of the external face of `A`. -/
def aU (i : ℕ) : Fin NA := C.fA^[i] C.yA
/-- The `k`-th dart of the backward run (the right boundary) of the external face of `A`. -/
def aL (k : ℕ) : Fin NA := C.fA^[C.ℓ + k] C.yA
/-- The `i`-th dart of the forward run (the left boundary) of the external face of `B`. -/
def bU (i : ℕ) : Fin NB := C.fB^[i] C.yB
/-- The `k`-th dart of the backward run of the external face of `B`. -/
def bL (k : ℕ) : Fin NB := C.fB^[C.h + k] C.yB

/-- `a` is on the right boundary of `A`. -/
def hasA (a : Fin NA) : Prop := ∃ k < C.h, a = C.aL k
/-- `b` is on the left boundary of `B`. -/
def hasB (b : Fin NB) : Prop := ∃ i < C.h, b = C.bU i

/-- The position of a right boundary dart of `A`. -/
def kA (a : Fin NA) : ℕ := if hk : C.hasA a then Classical.choose hk else 0
/-- The position of a left boundary dart of `B`. -/
def kB (b : Fin NB) : ℕ := if hk : C.hasB b then Classical.choose hk else 0

/-- The canonical representative of a dart of `A`: right boundary darts are replaced by the matching
backward seam dart of `B`. -/
def canA (a : Fin NA) : Fin NA ⊕ Fin NB :=
  if C.hasA a then Sum.inr (C.gB (C.bU (C.h - 1 - C.kA a))) else Sum.inl a

/-- The canonical representative of a dart of `B`: left boundary darts are replaced by the matching
forward seam dart of `A`. -/
def canB (b : Fin NB) : Fin NA ⊕ Fin NB :=
  if C.hasB b then Sum.inl (C.gA (C.aL (C.h - 1 - C.kB b))) else Sum.inr b

/-- Canonicalization on `Fin NA ⊕ Fin NB`. -/
def canon : Fin NA ⊕ Fin NB → Fin NA ⊕ Fin NB
  | Sum.inl a => C.canA a
  | Sum.inr b => C.canB b

/-- The glue darts: the canonical darts. -/
abbrev Dart : Type := {x : Fin NA ⊕ Fin NB // C.canon x = x}


/-! ### Runs -/

theorem fA_aU (i : ℕ) : C.fA (C.aU i) = C.aU (i + 1) := by
  simp [aU, Function.iterate_succ_apply']

theorem fA_aL (k : ℕ) : C.fA (C.aL k) = C.aL (k + 1) := by
  simp only [aL, ← add_assoc]; simp [Function.iterate_succ_apply']

theorem fB_bU (i : ℕ) : C.fB (C.bU i) = C.bU (i + 1) := by
  simp [bU, Function.iterate_succ_apply']

theorem fB_bL (k : ℕ) : C.fB (C.bL k) = C.bL (k + 1) := by
  simp only [bL, ← add_assoc]; simp [Function.iterate_succ_apply']

theorem aU_zero : C.aU 0 = C.yA := rfl

theorem bU_zero : C.bU 0 = C.yB := rfl

theorem aU_ℓ : C.aU C.ℓ = C.aL 0 := by simp [aU, aL]

theorem bU_h : C.bU C.h = C.bL 0 := by simp [bU, bL]

theorem aL_h : C.aL C.h = C.yA := shape_wrap C.shA

theorem bL_r : C.bL C.r = C.yB := shape_wrap C.shB

theorem ℓ_pos : 0 < C.ℓ := shape_pos_a C.shA

theorem h_pos : 0 < C.h := shape_pos_c C.shA

theorem r_pos : 0 < C.r := shape_pos_c C.shB

theorem aU_inj {i j : ℕ} (hi : i < C.ℓ) (hj : j < C.ℓ) (hij : C.aU i = C.aU j) : i = j :=
  shape_inj C.shA (by omega) (by omega) hij

theorem aL_inj {i j : ℕ} (hi : i < C.h) (hj : j < C.h) (hij : C.aL i = C.aL j) : i = j := by
  have := shape_inj C.shA (i := C.ℓ + i) (j := C.ℓ + j) (by omega) (by omega) hij
  omega

theorem aU_ne_aL {i k : ℕ} (hi : i < C.ℓ) (hk : k < C.h) : C.aU i ≠ C.aL k := by
  intro hik
  have := shape_inj C.shA (i := i) (j := C.ℓ + k) (by omega) (by omega) hik
  omega

theorem bU_inj {i j : ℕ} (hi : i < C.h) (hj : j < C.h) (hij : C.bU i = C.bU j) : i = j :=
  shape_inj C.shB (by omega) (by omega) hij

theorem bL_inj {i j : ℕ} (hi : i < C.r) (hj : j < C.r) (hij : C.bL i = C.bL j) : i = j := by
  have := shape_inj C.shB (i := C.h + i) (j := C.h + j) (by omega) (by omega) hij
  omega

theorem bU_ne_bL {i k : ℕ} (hi : i < C.h) (hk : k < C.r) : C.bU i ≠ C.bL k := by
  intro hik
  have := shape_inj C.shB (i := i) (j := C.h + k) (by omega) (by omega) hik
  omega

theorem tail_aU {i : ℕ} (hi : i < C.ℓ) : A.tail (C.aU i) := shape_b_lt C.shA hi

theorem not_tail_aL {k : ℕ} (hk : k < C.h) : ¬ A.tail (C.aL k) := shape_nb C.shA hk

theorem tail_bU {i : ℕ} (hi : i < C.h) : B.tail (C.bU i) := shape_b_lt C.shB hi

theorem not_tail_bL {k : ℕ} (hk : k < C.r) : ¬ B.tail (C.bL k) := shape_nb C.shB hk

theorem tail_gA_aL {k : ℕ} (hk : k < C.h) : A.tail (C.gA (C.aL k)) := by
  have := A.tail_iff (C.aL k) (C.nmA _)
  by_contra hc
  exact C.not_tail_aL hk (by tauto)

theorem tail_gB_bL {k : ℕ} (hk : k < C.r) : B.tail (C.gB (C.bL k)) := by
  have := B.tail_iff (C.bL k) (C.nmB _)
  by_contra hc
  exact C.not_tail_bL hk (by tauto)

theorem not_tail_gB_bU {i : ℕ} (hi : i < C.h) : ¬ B.tail (C.gB (C.bU i)) := by
  have := B.tail_iff (C.bU i) (C.nmB _)
  exact fun hc => (this.mp (C.tail_bU hi)) hc

theorem not_tail_gA_aU {i : ℕ} (hi : i < C.ℓ) : ¬ A.tail (C.gA (C.aU i)) := by
  have := A.tail_iff (C.aU i) (C.nmA _)
  exact fun hc => (this.mp (C.tail_aU hi)) hc

/-! ### Canonicalization -/

theorem hasA_aL {k : ℕ} (hk : k < C.h) : C.hasA (C.aL k) := ⟨k, hk, rfl⟩

theorem hasB_bU {i : ℕ} (hi : i < C.h) : C.hasB (C.bU i) := ⟨i, hi, rfl⟩

theorem kA_aL {k : ℕ} (hk : k < C.h) : C.kA (C.aL k) = k := by
  have hex := C.hasA_aL hk
  simp only [kA, hex, dite_true]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  exact (C.aL_inj h1 hk h2.symm)

theorem kB_bU {i : ℕ} (hi : i < C.h) : C.kB (C.bU i) = i := by
  have hex := C.hasB_bU hi
  simp only [kB, hex, dite_true]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  exact (C.bU_inj h1 hi h2.symm)

theorem canA_aL {k : ℕ} (hk : k < C.h) :
    C.canA (C.aL k) = Sum.inr (C.gB (C.bU (C.h - 1 - k))) := by
  simp [canA, C.hasA_aL hk, C.kA_aL hk]

theorem canA_of_not {a : Fin NA} (ha : ¬ C.hasA a) : C.canA a = Sum.inl a := by
  simp [canA, ha]

theorem canB_bU {i : ℕ} (hi : i < C.h) :
    C.canB (C.bU i) = Sum.inl (C.gA (C.aL (C.h - 1 - i))) := by
  simp [canB, C.hasB_bU hi, C.kB_bU hi]

theorem canB_of_not {b : Fin NB} (hb : ¬ C.hasB b) : C.canB b = Sum.inr b := by
  simp [canB, hb]

theorem not_hasA_gA_aL {k : ℕ} (hk : k < C.h) : ¬ C.hasA (C.gA (C.aL k)) := by
  rintro ⟨j, hj, hjj⟩
  exact C.not_tail_aL hj (hjj ▸ C.tail_gA_aL hk)

theorem not_hasB_gB_bU {i : ℕ} (hi : i < C.h) : ¬ C.hasB (C.gB (C.bU i)) := by
  rintro ⟨j, hj, hjj⟩
  exact C.not_tail_gB_bU hi (hjj ▸ C.tail_bU hj)

theorem canon_inl (a : Fin NA) : C.canon (Sum.inl a) = C.canA a := rfl

theorem canon_inr (b : Fin NB) : C.canon (Sum.inr b) = C.canB b := rfl

theorem canon_canon (x : Fin NA ⊕ Fin NB) : C.canon (C.canon x) = C.canon x := by
  rcases x with a | b
  · by_cases ha : C.hasA a
    · obtain ⟨k, hk, rfl⟩ := ha
      rw [canon_inl, C.canA_aL hk, canon_inr, C.canB_of_not (C.not_hasB_gB_bU (by omega))]
    · rw [canon_inl, C.canA_of_not ha, canon_inl, C.canA_of_not ha]
  · by_cases hb : C.hasB b
    · obtain ⟨i, hi, rfl⟩ := hb
      rw [canon_inr, C.canB_bU hi, canon_inl, C.canA_of_not (C.not_hasA_gA_aL (by omega))]
    · rw [canon_inr, C.canB_of_not hb, canon_inr, C.canB_of_not hb]

theorem canon_mem (x : Fin NA ⊕ Fin NB) : C.canon (C.canon x) = C.canon x := C.canon_canon x

/-- The canonical dart of any element. -/
def toDart (x : Fin NA ⊕ Fin NB) : C.Dart := ⟨C.canon x, C.canon_canon x⟩

theorem inl_valid {a : Fin NA} (ha : ¬ C.hasA a) : C.canon (Sum.inl a) = Sum.inl a := by
  rw [canon_inl, C.canA_of_not ha]

theorem inr_valid {b : Fin NB} (hb : ¬ C.hasB b) : C.canon (Sum.inr b) = Sum.inr b := by
  rw [canon_inr, C.canB_of_not hb]

theorem not_hasA_of_valid {a : Fin NA} (h : C.canon (Sum.inl a) = Sum.inl a) : ¬ C.hasA a := by
  rintro ⟨k, hk, rfl⟩
  rw [canon_inl, C.canA_aL hk] at h
  cases h

theorem not_hasB_of_valid {b : Fin NB} (h : C.canon (Sum.inr b) = Sum.inr b) : ¬ C.hasB b := by
  rintro ⟨i, hi, rfl⟩
  rw [canon_inr, C.canB_bU hi] at h
  cases h

end SeamCfg

end CutGlue

end BipolarBusemann

end
