/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamFirst

/-!
# The glue of two maps along a seam (packet CG7, part 9): rotation cycles and the embeddings

Consequences of the first-return theorems: two darts of `A` are in the same rotation cycle of `A` iff
their images are in the same rotation cycle of the glue (`sameCycle_iA_iff`), and the same for `B`.
Every dart of the glue comes from `A` or `B`, and a rotation cycle of the glue meeting both sides
contains a dart `iA (aL k)`, `k ≤ h` (`cross`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function

section FR

variable {D X : Type*} (π : Equiv.Perm D) (ι : X → D)
  (σ : Equiv.Perm X)

theorem fr_sameCycle_step (_hι : Function.Injective ι)
    (hFR : ∀ x, FirstRet π (Set.range ι) (ι x) (ι (σ x))) (x : X) :
    π.SameCycle (ι x) (ι (σ x)) := by
  obtain ⟨k, -, hk, -⟩ := hFR x
  rw [← hk]
  exact ⟨(k : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩

theorem fr_iterate [Finite D] [Finite X] (hι : Function.Injective ι)
    (hFR : ∀ x, FirstRet π (Set.range ι) (ι x) (ι (σ x))) :
    ∀ (m : ℕ) (a b : X), π^[m] (ι a) = ι b → σ.SameCycle a b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : a = b := hι (by simpa using hm)
      subst this; exact Equiv.Perm.SameCycle.refl _ _
    · obtain ⟨k, hk0, hk, hmin⟩ := hFR a
      have hkm : k ≤ m := by
        by_contra hlt
        exact hmin m hpos (by omega) ⟨b, hm.symm⟩
      have h2 : π^[m - k] (ι (σ a)) = ι b := by
        rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hkm]; exact hm
      have := ih (m - k) (by omega) _ _ h2
      exact Equiv.Perm.sameCycle_apply_left.mp this

theorem fr_sameCycle_iff [Finite D] [Finite X] (hι : Function.Injective ι)
    (hFR : ∀ x, FirstRet π (Set.range ι) (ι x) (ι (σ x))) (a b : X) :
    π.SameCycle (ι a) (ι b) ↔ σ.SameCycle a b := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hn
    exact fr_iterate π ι σ hι hFR n a b hn
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    clear hn h
    induction n generalizing a with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact (fr_sameCycle_step π ι σ hι hFR a).trans (ih (σ a))

end FR

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

theorem sameCycle_iA_iff (a b : Fin NA) :
    C.rotP.SameCycle (C.iA a) (C.iA b) ↔ C.sA.SameCycle a b :=
  fr_sameCycle_iff C.rotP C.iA C.sA C.iA_injective C.firstRet_A a b

theorem sameCycle_iB_iff (a b : Fin NB) :
    C.rotP.SameCycle (C.iB a) (C.iB b) ↔ C.sB.SameCycle a b :=
  fr_sameCycle_iff C.rotP C.iB C.sB C.iB_injective C.firstRet_B a b

theorem dart_cases (x : C.Dart) : (∃ a, x = C.iA a) ∨ ∃ b, x = C.iB b := by
  obtain ⟨x, hx⟩ := x
  rcases x with a | b
  · exact Or.inl ⟨a, (C.iA_of_not (C.not_hasA_of_valid hx)).symm⟩
  · exact Or.inr ⟨b, (C.iB_of_not (C.not_hasB_of_valid hx)).symm⟩

end SeamCfg

end CutGlue

end BipolarBusemann

end
