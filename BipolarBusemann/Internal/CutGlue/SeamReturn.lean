/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamCycle

/-!
# The glue of two maps along a seam (packet CG7, part 7): first returns

The rotation of the glue restricted (by first return) to the darts coming from `A` is the rotation of
`A`, and the same for `B`: `firstRet_A` and `firstRet_B`.  (These are the statements that
`IsRestriction (glue) A iA` and `IsRestriction (glue) B iB` consist of, on the dart type of the
glue.)
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function

/-- `π^[k] x = y` for some `k > 0`, and no iterate strictly between lies in `S`. -/
def FirstRet {D : Type*} (π : Equiv.Perm D) (S : Set D) (x y : D) : Prop :=
  ∃ k, 0 < k ∧ π^[k] x = y ∧ ∀ j, 0 < j → j < k → π^[j] x ∉ S

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

theorem not_inSA_iff {a : Fin NA} : ¬ C.inSA a ↔ ¬ C.hasA a ∧ a ≠ C.yA := by
  rw [C.inSA_iff, not_or]

theorem not_inSB_iff {b : Fin NB} : ¬ C.inSB b ↔ ¬ C.hasB b ∧ b ≠ C.bL 0 := by
  rw [C.inSB_iff, not_or]

theorem walkA (a₀ : Fin NA) (n : ℕ) (h : ∀ m < n, ¬ C.inSA (C.sA^[m] a₀)) :
    C.rotP^[n] (C.iA a₀) = C.iA (C.sA^[n] a₀) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun m hm => h m (by omega))]
    have hn := C.not_inSA_iff.mp (h n (by omega))
    rw [C.rotP_iA hn.1 hn.2, Function.iterate_succ_apply']

theorem walkB (b₀ : Fin NB) (n : ℕ) (h : ∀ m < n, ¬ C.inSB (C.sB^[m] b₀)) :
    C.rotP^[n] (C.iB b₀) = C.iB (C.sB^[n] b₀) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun m hm => h m (by omega))]
    have hn := C.not_inSB_iff.mp (h n (by omega))
    rw [C.rotP_iB hn.1 hn.2, Function.iterate_succ_apply']

theorem iB_mem_range_iA {b : Fin NB} (h : ∃ a, C.iA a = C.iB b) :
    C.hasB b ∨ ∃ t < C.h, b = C.gB (C.bU t) := by
  obtain ⟨a, ha⟩ := h
  by_cases hb : C.hasB b
  · exact Or.inl hb
  · right
    have h1 := congrArg Subtype.val ha
    rw [C.iA_val, C.iB_val, C.canB_of_not hb] at h1
    by_cases hA : C.hasA a
    · obtain ⟨k, hk, rfl⟩ := hA
      rw [C.canA_aL hk, Sum.inr.injEq] at h1
      exact ⟨C.h - 1 - k, by omega, h1.symm⟩
    · rw [C.canA_of_not hA] at h1
      cases h1

theorem iA_mem_range_iB {a : Fin NA} (h : ∃ b, C.iB b = C.iA a) :
    C.hasA a ∨ ∃ t < C.h, a = C.gA (C.aL t) := by
  obtain ⟨b, hb⟩ := h
  by_cases ha : C.hasA a
  · exact Or.inl ha
  · right
    have h1 := congrArg Subtype.val hb
    rw [C.iA_val, C.iB_val, C.canA_of_not ha] at h1
    by_cases hB : C.hasB b
    · obtain ⟨i, hi, rfl⟩ := hB
      rw [C.canB_bU hi, Sum.inl.injEq] at h1
      exact ⟨C.h - 1 - i, by omega, h1.symm⟩
    · rw [C.canB_of_not hB] at h1
      cases h1

theorem not_hasB_bU_h : ¬ C.hasB (C.bU C.h) := by
  rw [C.bU_h]; exact C.not_hasB_bL C.r_pos

theorem not_hasA_aL_h : ¬ C.hasA (C.aL C.h) := by
  rw [C.aL_h]; exact C.not_hasA_yA

/-- The run of the glue rotation inside the `B`-cycle at the seam vertex `j`. -/
theorem retB_run {j n : ℕ} (hj : j ≤ C.h) (hn : n = minimalPeriod C.sB (C.sB (C.bU j)) - 1) :
    C.rotP^[n] (C.iB (C.sB (C.bU j))) = C.iB (C.bU j) ∧
    (∀ m < n, (0 < m ∨ j = 0) → C.iB (C.sB^[m] (C.sB (C.bU j))) ∉ Set.range C.iA) ∧
    (j = C.h → 0 < n → C.iB (C.bU j) ∉ Set.range C.iA) := by
  obtain ⟨hlast, hb, hc⟩ := C.cycB hj
  rw [← hn] at hlast hb hc
  refine ⟨?_, fun m hm hm0 hr => ?_, fun hjh hn0 hr => ?_⟩
  · rw [C.walkB _ n hb, hlast]
  · rcases C.iB_mem_range_iA hr with h1 | ⟨t, ht, h2⟩
    · exact hb m hm (C.inSB_iff.mpr (Or.inl h1))
    · obtain ⟨h3, h4⟩ := hc m hm.le t ht h2
      rcases hm0 with h5 | h5
      · omega
      · omega
  · rcases C.iB_mem_range_iA hr with h1 | ⟨t, ht, h2⟩
    · subst hjh; exact C.not_hasB_bU_h h1
    · rw [← hlast] at h2
      obtain ⟨h3, h4⟩ := hc n le_rfl t ht h2
      omega

theorem retA_run {k n : ℕ} (hk : k ≤ C.h) (hn : n = minimalPeriod C.sA (C.sA (C.aL k)) - 1) :
    C.rotP^[n] (C.iA (C.sA (C.aL k))) = C.iA (C.aL k) ∧
    (∀ m < n, (0 < m ∨ k = 0) → C.iA (C.sA^[m] (C.sA (C.aL k))) ∉ Set.range C.iB) ∧
    (k = C.h → 0 < n → C.iA (C.aL k) ∉ Set.range C.iB) := by
  obtain ⟨hlast, hb, hc⟩ := C.cycA hk
  rw [← hn] at hlast hb hc
  refine ⟨?_, fun m hm hm0 hr => ?_, fun hkh hn0 hr => ?_⟩
  · rw [C.walkA _ n hb, hlast]
  · rcases C.iA_mem_range_iB hr with h1 | ⟨t, ht, h2⟩
    · exact hb m hm (C.inSA_iff.mpr (Or.inl h1))
    · obtain ⟨h3, h4⟩ := hc m hm.le t ht h2
      rcases hm0 with h5 | h5
      · omega
      · omega
  · rcases C.iA_mem_range_iB hr with h1 | ⟨t, ht, h2⟩
    · subst hkh; exact C.not_hasA_aL_h h1
    · rw [← hlast] at h2
      obtain ⟨h3, h4⟩ := hc n le_rfl t ht h2
      omega

end SeamCfg

end CutGlue

end BipolarBusemann

end
