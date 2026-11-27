/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamRestr

/-!
# The glue of two maps along a seam (packet CG7, part 10): rotation cycles meeting both sides

A rotation cycle of the glue containing a dart of `A` and a dart of `B` contains a dart
`iA (aL k)`, `k ≤ h`, i.e. it is a seam vertex (`cross`).  Consequently the vertices of the glue are
the vertices of `A` and the vertices of `B`, identified exactly along the seam vertices
(`vertex_cross`).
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

theorem iA_gA_aL_mem (t : ℕ) (ht : t < C.h) :
    C.iA (C.gA (C.aL t)) = C.iB (C.bU (C.h - 1 - t)) := by
  rw [C.iB_bU (by omega), show C.h - 1 - (C.h - 1 - t) = t by omega]

theorem cross {a : Fin NA} {b : Fin NB} (h : C.rotP.SameCycle (C.iA a) (C.iB b)) :
    ∃ k ≤ C.h, C.rotP.SameCycle (C.iA a) (C.iA (C.aL k)) := by
  by_contra hcon
  push Not at hcon
  -- the cycle contains no seam dart
  have hseam : ∀ x, x ∈ Set.range C.iA → x ∈ Set.range C.iB → C.rotP.SameCycle (C.iA a) x →
      False := by
    rintro x ⟨a'', rfl⟩ ⟨b'', hb''⟩ hx
    rcases C.iB_mem_range_iA ⟨a'', hb''.symm⟩ with ⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩
    · -- `b'' = bU i`
      rw [C.iB_bU hi] at hb''
      have e := C.iA_injective hb''
      subst e
      have h2 : C.rotP.SameCycle (C.iA a) (C.iA (C.aL (C.h - i))) :=
        hx.trans ((C.sameCycle_iA_iff _ _).mpr (by
          have := C.sameCycle_gA_aL (C.h - 1 - i)
          rwa [show C.h - 1 - i + 1 = C.h - i by omega] at this))
      exact hcon _ (by omega) h2
    · -- `b'' = gB (bU t)`
      have e : C.iA (C.aL (C.h - 1 - t)) = C.iB (C.gB (C.bU t)) := by
        rw [C.iA_aL (by omega), show C.h - 1 - (C.h - 1 - t) = t by omega]
      have e2 := C.iA_injective (e.trans hb'')
      subst e2
      exact hcon _ (by omega) hx
  -- along the cycle we stay in the `A`-only darts
  have hinv : ∀ m : ℕ, C.rotP^[m] (C.iA a) ∈ Set.range C.iA ∧
      C.rotP^[m] (C.iA a) ∉ Set.range C.iB := by
    intro m
    have hz : ∀ m : ℕ, C.rotP.SameCycle (C.iA a) (C.rotP^[m] (C.iA a)) := fun m =>
      shape_sameCycle C.rotP _ m
    induction m with
    | zero =>
      refine ⟨⟨a, rfl⟩, fun hb => hseam _ ⟨a, rfl⟩ hb (Equiv.Perm.SameCycle.refl _ _)⟩
    | succ m ih =>
      obtain ⟨⟨a'', ha''⟩, hnb⟩ := ih
      have hA : ¬ C.inSA a'' := by
        intro hin
        rw [C.inSA_iff] at hin
        rcases hin with hh | hh
        · apply hnb
          rw [← ha'']
          obtain ⟨k, hk, rfl⟩ := hh
          exact ⟨_, (C.iA_aL hk).symm⟩
        · subst hh
          have : C.rotP.SameCycle (C.iA a) (C.iA (C.aL C.h)) := by
            rw [C.aL_h, ha'']; exact hz m
          exact hcon _ le_rfl this
      have hn := C.not_inSA_iff.mp hA
      have h1 : C.rotP (C.rotP^[m] (C.iA a)) = C.iA (C.sA a'') := by
        rw [← ha'']; exact C.rotP_iA hn.1 hn.2
      rw [Function.iterate_succ_apply', h1]
      refine ⟨⟨_, rfl⟩, fun hb => hseam _ ⟨_, rfl⟩ hb ?_⟩
      have := hz (m + 1)
      rwa [Function.iterate_succ_apply', h1] at this
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hn
  exact (hinv n).2 ⟨b, hn.symm⟩

end SeamCfg

end CutGlue

end BipolarBusemann

end
