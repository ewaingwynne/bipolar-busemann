/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KSubDM
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Internal.CutGlue.IsoBasic

/-!
# Uniqueness of `KSubDM` maps up to `DIso` (packet G78b, deliverable 1)

Two finite maps with `KSubDM` data for the same `(s, D, Xm, o)` are `DIso`: the rotation is the
first-return rotation of `s` to the dart set, hence determined, and the external face is the one
containing `o`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace BeadLink

/-- The dart correspondence between two `KSubDM` maps for the same data. -/
def ksubEquiv {N N' : ℕ} {s : KState} {D Xm : Set ℕ} {o : ℕ}
    {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (K : KSubDM s D Xm o M) (K' : KSubDM s D Xm o M') : Fin N ≃ Fin N' :=
  K.e.trans K'.e.symm

theorem ksubEquiv_val {N N' : ℕ} {s : KState} {D Xm : Set ℕ} {o : ℕ}
    {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (K : KSubDM s D Xm o M) (K' : KSubDM s D Xm o M') (x : Fin N) :
    (K'.e (ksubEquiv K K' x)).1 = (K.e x).1 := by
  simp [ksubEquiv]

theorem ksub_rot_eq {N N' : ℕ} {s : KState} {D Xm : Set ℕ} {o : ℕ}
    {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (K : KSubDM s D Xm o M) (K' : KSubDM s D Xm o M') (x : Fin N) :
    ksubEquiv K K' (M.rot x) = M'.rot (ksubEquiv K K' x) := by
  obtain ⟨m, hm, e1, mn1⟩ := K.rot x
  obtain ⟨m', hm', e2, mn2⟩ := K'.rot (ksubEquiv K K' x)
  rw [ksubEquiv_val K K' x] at e2 mn2
  apply K'.e.injective
  apply Subtype.ext
  rw [ksubEquiv_val K K']
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd ⟨(K.e (M.rot x)).2.1, (K.e (M.rot x)).2.2⟩ (mn2 m hm h _ e1)
  · subst h; rw [e1] at e2; exact (Option.some.inj e2)
  · exact absurd ⟨(K'.e (M'.rot (ksubEquiv K K' x))).2.1, (K'.e (M'.rot (ksubEquiv K K' x))).2.2⟩
      (mn1 m' hm' h _ e2)

/-- Uniqueness of `KSubDM` maps up to `DIso`. -/
theorem ksubDM_diso {N N' : ℕ} {s : KState} {D Xm : Set ℕ} {o : ℕ}
    {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (K : KSubDM s D Xm o M) (K' : KSubDM s D Xm o M') : Nonempty (DIso M M') := by
  have hα : ∀ d, ksubEquiv K K' (M.edgeInv d) = M'.edgeInv (ksubEquiv K K' d) := fun d => by
    apply K'.e.injective; apply Subtype.ext
    rw [ksubEquiv_val, K.edgeInv, K'.edgeInv, ksubEquiv_val]
  have hρ := ksub_rot_eq K K'
  have hφ : ∀ d, ksubEquiv K K' (M.toCombinatorialMap.faceSucc d) =
      M'.toCombinatorialMap.faceSucc (ksubEquiv K K' d) := by
    intro d
    change ksubEquiv K K' (M.rot.symm (M.edgeInv d)) = M'.rot.symm (M'.edgeInv (ksubEquiv K K' d))
    rw [Equiv.eq_symm_apply, ← hρ, Equiv.apply_symm_apply, hα]
  have hmiss : ∀ d, M.missing d ↔ M'.missing (ksubEquiv K K' d) := fun d => by
    rw [K.missing, K'.missing, ksubEquiv_val]
  have hout : ksubEquiv K K' M.outer = M'.outer := by
    apply K'.e.injective; apply Subtype.ext
    rw [ksubEquiv_val, K.outer, K'.outer]
  refine ⟨{ e := ksubEquiv K K'
            edgeInv := hα
            rot := hρ
            missing := hmiss
            tail := ?_
            outer := ?_ }⟩
  · intro d
    rw [K.tail, K'.tail, ksubEquiv_val, hmiss]
  · intro d
    change M.toCombinatorialMap.faceSucc.SameCycle M.outer d ↔
      M'.toCombinatorialMap.faceSucc.SameCycle M'.outer (ksubEquiv K K' d)
    rw [← hout]
    exact CutGlue.sameCycle_iff_of_semiconj (ksubEquiv K K') _ _ hφ M.outer d

end BeadLink

end BipolarBusemann

end
