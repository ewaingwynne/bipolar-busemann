/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamPoles

/-!
# The glue of two maps along a seam (packet CG7, part 14): the external face

The external face of the glue is the cycle `UL(A) ++ LR(B)`: `iA (aU 0), …, iA (aU (ℓ-1)),
iB (bL 0), …, iB (bL (r-1))`.  Hence the glue has `ℓ` forward and `r` backward darts on its external
face.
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

/-- The `n`-th dart of the external cycle of the glue. -/
def ocyc (n : ℕ) : C.Dart := if n < C.ℓ then C.iA (C.aU n) else C.iB (C.bL (n - C.ℓ))

theorem ocyc_of_lt {n : ℕ} (h : n < C.ℓ) : C.ocyc n = C.iA (C.aU n) := by simp [ocyc, h]

theorem ocyc_of_ge {n : ℕ} (h : ¬ n < C.ℓ) : C.ocyc n = C.iB (C.bL (n - C.ℓ)) := by simp [ocyc, h]

theorem outerD_eq : C.outerD = C.ocyc 0 := by
  rw [C.ocyc_of_lt C.ℓ_pos]
  exact (C.iA_of_not C.not_hasA_yA).symm

theorem phiP_ocyc {n : ℕ} (hn : n + 1 < C.ℓ + C.r) : C.phiP (C.ocyc n) = C.ocyc (n + 1) := by
  by_cases h1 : n + 1 < C.ℓ
  · have h0 : n < C.ℓ := by omega
    rw [C.ocyc_of_lt h0, C.ocyc_of_lt h1, C.iA_of_not (C.not_hasA_aU h0)]
    apply Subtype.ext
    change C.phiT (Sum.inl (C.aU n)) = _
    rw [C.phiT_inl_of_ne (C.not_hasA_aU h0)
      (fun h => by have := C.aU_inj h0 (by omega) h; omega), C.fA_aU, C.iA_of_not (C.not_hasA_aU h1)]
  · by_cases h2 : n + 1 = C.ℓ
    · have h0 : n < C.ℓ := by omega
      rw [C.ocyc_of_lt h0, C.ocyc_of_ge (by omega), C.iA_of_not (C.not_hasA_aU h0),
        C.iB_of_not (C.not_hasB_bL (by omega))]
      apply Subtype.ext
      change C.phiT (Sum.inl (C.aU n)) = _
      have : n = C.ℓ - 1 := by omega
      subst this
      rw [C.phiT_inl_last]
      simp [h2]
    · have h0 : ¬ n < C.ℓ := by omega
      have hj : n - C.ℓ + 1 < C.r := by omega
      rw [C.ocyc_of_ge h0, C.ocyc_of_ge (by omega), C.iB_of_not (C.not_hasB_bL (by omega)),
        C.iB_of_not (C.not_hasB_bL (by omega))]
      apply Subtype.ext
      change C.phiT (Sum.inr (C.bL (n - C.ℓ))) = _
      rw [C.phiT_inr_of_ne (C.not_hasB_bL (by omega))
        (fun h => by have := C.bL_inj (by omega) (by omega) h; omega), C.fB_bL]
      simp only [Sum.inr.injEq]
      congr 1
      omega

theorem phiP_ocyc_last : C.phiP (C.ocyc (C.ℓ + C.r - 1)) = C.ocyc 0 := by
  have hr := C.r_pos
  have hl := C.ℓ_pos
  rw [C.ocyc_of_ge (by omega), ← C.outerD_eq,
    C.iB_of_not (C.not_hasB_bL (by omega))]
  apply Subtype.ext
  change C.phiT (Sum.inr (C.bL (C.ℓ + C.r - 1 - C.ℓ))) = _
  rw [show C.ℓ + C.r - 1 - C.ℓ = C.r - 1 by omega, C.phiT_inr_last]
  rfl

theorem phiP_iterate_ocyc (n : ℕ) (hn : n < C.ℓ + C.r) : C.phiP^[n] (C.ocyc 0) = C.ocyc n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega), C.phiP_ocyc hn]

theorem phiP_iterate_wrap : C.phiP^[C.ℓ + C.r] (C.ocyc 0) = C.ocyc 0 := by
  have hr := C.r_pos
  have hl := C.ℓ_pos
  rw [show C.ℓ + C.r = (C.ℓ + C.r - 1) + 1 by omega, Function.iterate_succ_apply',
    C.phiP_iterate_ocyc _ (by omega), C.phiP_ocyc_last]

theorem isOuter_iff (x : C.Dart) :
    C.glueMap.IsOuter x ↔ ∃ n < C.ℓ + C.r, x = C.ocyc n := by
  have hf : C.glueMap.toCombinatorialMap.faceSucc = C.phiP := C.glueMap_faceSucc
  have hper : Function.IsPeriodicPt C.phiP (C.ℓ + C.r) (C.ocyc 0) := C.phiP_iterate_wrap
  have hpos : 0 < C.ℓ + C.r := by have := C.ℓ_pos; omega
  constructor
  · intro h
    change (C.glueMap.toCombinatorialMap.faceSucc).SameCycle C.outerD x at h
    rw [hf, C.outerD_eq] at h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hm
    refine ⟨m % (C.ℓ + C.r), Nat.mod_lt _ hpos, ?_⟩
    rw [← hm, ← C.phiP_iterate_ocyc _ (Nat.mod_lt _ hpos), hper.iterate_mod_apply]
  · rintro ⟨n, hn, rfl⟩
    change (C.glueMap.toCombinatorialMap.faceSucc).SameCycle C.outerD _
    rw [hf, C.outerD_eq, ← C.phiP_iterate_ocyc n hn]
    exact shape_sameCycle _ _ _

theorem iB_gB_bU {t : ℕ} (ht : t < C.h) :
    C.iB (C.gB (C.bU t)) = C.iA (C.aL (C.h - 1 - t)) := by
  rw [C.iA_aL (by omega), show C.h - 1 - (C.h - 1 - t) = t by omega]

theorem iA_aU_ne_iB_bL {i j : ℕ} (hi : i < C.ℓ) (hj : j < C.r) :
    C.iA (C.aU i) ≠ C.iB (C.bL j) := by
  intro h
  rcases C.iB_mem_range_iA ⟨_, h⟩ with h3 | ⟨t, ht, h3⟩
  · exact C.not_hasB_bL hj h3
  · rw [h3, C.iB_gB_bU ht] at h
    exact C.aU_ne_aL hi (by omega) (C.iA_injective h)

theorem ocyc_inj {n n' : ℕ} (hn : n < C.ℓ + C.r) (hn' : n' < C.ℓ + C.r)
    (h : C.ocyc n = C.ocyc n') : n = n' := by
  by_cases h1 : n < C.ℓ <;> by_cases h2 : n' < C.ℓ
  · rw [C.ocyc_of_lt h1, C.ocyc_of_lt h2] at h
    exact C.aU_inj h1 h2 (C.iA_injective h)
  · exfalso
    rw [C.ocyc_of_lt h1, C.ocyc_of_ge h2] at h
    exact C.iA_aU_ne_iB_bL h1 (by omega) h
  · exfalso
    rw [C.ocyc_of_ge h1, C.ocyc_of_lt h2] at h
    exact C.iA_aU_ne_iB_bL h2 (by omega) h.symm
  · rw [C.ocyc_of_ge h1, C.ocyc_of_ge h2] at h
    have := C.bL_inj (by omega) (by omega) (C.iB_injective h)
    omega

theorem tail_ocyc_lt {n : ℕ} (h : n < C.ℓ) : C.glueMap.tail (C.ocyc n) := by
  rw [C.ocyc_of_lt h]
  exact (C.tailD_iA _).mpr (C.tail_aU h)

theorem not_tail_ocyc_ge {n : ℕ} (h : ¬ n < C.ℓ) (hn : n < C.ℓ + C.r) :
    ¬ C.glueMap.tail (C.ocyc n) := by
  rw [C.ocyc_of_ge h]
  exact fun ht => C.not_tail_bL (by omega) ((C.tailD_iB _).mp ht)

theorem card_left : Nat.card {x : C.Dart // C.glueMap.IsOuter x ∧ ¬ C.glueMap.missing x ∧
    C.glueMap.tail x} = C.ℓ := by
  rw [← Nat.card_fin C.ℓ]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun i : Fin C.ℓ =>
    (⟨C.ocyc i, (C.isOuter_iff _).mpr ⟨i, by have := C.r_pos; omega, rfl⟩, fun h => h,
      C.tail_ocyc_lt i.2⟩ : {x : C.Dart // C.glueMap.IsOuter x ∧ ¬ C.glueMap.missing x ∧
        C.glueMap.tail x})) ⟨?_, ?_⟩)
  · intro i j h
    have := C.ocyc_inj (by have := C.r_pos; omega) (by have := C.r_pos; omega)
      (congrArg Subtype.val h)
    exact Fin.ext this
  · rintro ⟨x, hx, -, ht⟩
    obtain ⟨n, hn, rfl⟩ := (C.isOuter_iff x).mp hx
    by_cases h1 : n < C.ℓ
    · exact ⟨⟨n, h1⟩, rfl⟩
    · exact absurd ht (C.not_tail_ocyc_ge h1 hn)

theorem card_right : Nat.card {x : C.Dart // C.glueMap.IsOuter x ∧ ¬ C.glueMap.missing x ∧
    ¬ C.glueMap.tail x} = C.r := by
  rw [← Nat.card_fin C.r]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun j : Fin C.r =>
    (⟨C.ocyc (C.ℓ + j), (C.isOuter_iff _).mpr ⟨C.ℓ + j, by omega, rfl⟩, fun h => h,
      C.not_tail_ocyc_ge (by omega) (by omega)⟩ : {x : C.Dart // C.glueMap.IsOuter x ∧
        ¬ C.glueMap.missing x ∧ ¬ C.glueMap.tail x})) ⟨?_, ?_⟩)
  · intro i j h
    have := C.ocyc_inj (by omega) (by omega) (congrArg Subtype.val h)
    exact Fin.ext (by omega)
  · rintro ⟨x, hx, -, ht⟩
    obtain ⟨n, hn, rfl⟩ := (C.isOuter_iff x).mp hx
    by_cases h1 : n < C.ℓ
    · exact absurd (C.tail_ocyc_lt h1) ht
    · exact ⟨⟨n - C.ℓ, by omega⟩, by
        apply Subtype.ext
        change C.ocyc (C.ℓ + (n - C.ℓ)) = C.ocyc n
        congr 1; omega⟩

end SeamCfg

end CutGlue

end BipolarBusemann

end
