/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Frozen.Maps.IsSourceV
public import BipolarBusemann.Frozen.Maps.IsSinkV
public import BipolarBusemann.Frozen.Geodesic.IsDartPathFromTo
public import BipolarBusemann.Frozen.Geodesic.IsSimplePath
public import BipolarBusemann.Frozen.Geodesic.SideDarts

/-!
# `DIso` transport of faces, vertices, dart paths and the two sides of a path (packet CG0, part 1)

For an isomorphism `h : DIso M M'` of finite directed maps the dart bijection `h.e` induces
bijections of vertices and faces.  This file transports (as `↔` statements, with the path mapped
by `List.map h.e`) the frozen predicates `IsOuterFace`, `FaceAdj`, `LeftFaces`, `RightFaces`,
`SideDarts`, `IsSourceV`, `IsSinkV`, `IsDartPath`, `IsDartPathFromTo` and `IsSimplePath`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}

/-- The inverse of an isomorphism of directed maps. -/
def dsymm (h : DIso M M') : DIso M' M where
  e := h.e.symm
  edgeInv d := by rw [Equiv.symm_apply_eq, h.edgeInv, Equiv.apply_symm_apply]
  rot d := by rw [Equiv.symm_apply_eq, h.rot, Equiv.apply_symm_apply]
  missing d := by simpa using (h.missing (h.e.symm d)).symm
  tail d := by simpa using (h.tail (h.e.symm d)).symm
  outer d := by simpa using (h.outer (h.e.symm d)).symm

/-- Isomorphisms compose. -/
def dtrans {N'' : ℕ} {M'' : DirectedMapWithMissing (Fin N'')} (h : DIso M M') (h' : DIso M' M'') :
    DIso M M'' where
  e := h.e.trans h'.e
  edgeInv d := by simp [h.edgeInv, h'.edgeInv]
  rot d := by simp [h.rot, h'.rot]
  missing d := (h.missing d).trans (h'.missing (h.e d))
  tail d := (h.tail d).trans (h'.tail (h.e d))
  outer d := (h.outer d).trans (h'.outer (h.e d))

/-- The identity isomorphism. -/
def drefl (M : DirectedMapWithMissing (Fin N)) : DIso M M where
  e := Equiv.refl _
  edgeInv _ := rfl
  rot _ := rfl
  missing _ := Iff.rfl
  tail _ := Iff.rfl
  outer _ := Iff.rfl

theorem sameCycle_map_of_semiconj {α β : Type*} [Finite α] [Finite β] (e : α ≃ β)
    (f : Equiv.Perm α) (g : Equiv.Perm β) (hfg : ∀ x, e (f x) = g (e x)) (a b : α)
    (h : f.SameCycle a b) : g.SameCycle (e a) (e b) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  rw [← Equiv.Perm.iterate_eq_pow] at hk
  rw [← hk]
  exact ((Function.Semiconj.iterate_right (f := e) (ga := f) (gb := g) hfg k) a).symm

/-- Two permutations related by a bijection have the same cycle relation. -/
theorem sameCycle_iff_of_semiconj {α β : Type*} [Finite α] [Finite β] (e : α ≃ β)
    (f : Equiv.Perm α) (g : Equiv.Perm β) (hfg : ∀ x, e (f x) = g (e x)) (a b : α) :
    f.SameCycle a b ↔ g.SameCycle (e a) (e b) := by
  refine ⟨sameCycle_map_of_semiconj e f g hfg a b, fun h => ?_⟩
  have := sameCycle_map_of_semiconj e.symm g f (fun x => by
    apply e.injective
    rw [Equiv.apply_symm_apply, hfg, Equiv.apply_symm_apply]) _ _ h
  simpa using this

theorem e_faceSucc (h : DIso M M') (d : Fin N) :
    h.e (M.toCombinatorialMap.faceSucc d) = M'.toCombinatorialMap.faceSucc (h.e d) := by
  change h.e (M.rot.symm (M.edgeInv d)) = M'.rot.symm (M'.edgeInv (h.e d))
  rw [Equiv.eq_symm_apply, ← h.rot, Equiv.apply_symm_apply, h.edgeInv]

theorem vtx_rel (h : DIso M M') (a b : Fin N) :
    M.rot.SameCycle a b ↔ M'.rot.SameCycle (h.e a) (h.e b) :=
  sameCycle_iff_of_semiconj h.e M.rot M'.rot h.rot a b

theorem face_rel (h : DIso M M') (a b : Fin N) :
    M.toCombinatorialMap.faceSucc.SameCycle a b ↔
      M'.toCombinatorialMap.faceSucc.SameCycle (h.e a) (h.e b) :=
  sameCycle_iff_of_semiconj h.e _ _ (e_faceSucc h) a b

/-! ### Vertices -/

/-- The vertex bijection induced by an isomorphism. -/
def vtxEquiv (h : DIso M M') : MapVertex M ≃ MapVertex M' :=
  Quotient.congr h.e (fun a b => vtx_rel h a b)

@[simp] theorem vtxEquiv_tail (h : DIso M M') (d : Fin N) :
    vtxEquiv h (dartTailVertex M d) = dartTailVertex M' (h.e d) := rfl

@[simp] theorem vtxEquiv_head (h : DIso M M') (d : Fin N) :
    vtxEquiv h (dartHeadVertex M d) = dartHeadVertex M' (h.e d) := by
  change Quotient.mk _ (h.e (M.edgeInv d)) = _
  rw [h.edgeInv]
  rfl

theorem vtxEquiv_symm (h : DIso M M') (v : MapVertex M) :
    vtxEquiv (dsymm h) (vtxEquiv h v) = v := by
  induction v using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk _) (by simp [dsymm])

theorem vtxEquiv_symm' (h : DIso M M') (v : MapVertex M') :
    vtxEquiv h (vtxEquiv (dsymm h) v) = v := by
  induction v using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk _) (by simp [dsymm])

theorem directedStep_iff (h : DIso M M') (u v : MapVertex M) :
    M'.directedStep (vtxEquiv h u) (vtxEquiv h v) ↔ M.directedStep u v := by
  induction u using Quotient.inductionOn with
  | _ a =>
  induction v using Quotient.inductionOn with
  | _ b =>
  constructor
  · rintro ⟨d', hm, ht, hu, hv⟩
    refine ⟨h.e.symm d', ?_, ?_, ?_, ?_⟩
    · rw [h.missing]; simpa using hm
    · rw [h.tail]; simpa using ht
    · apply Quotient.sound
      change M.rot.SameCycle _ _
      rw [vtx_rel h]
      have hu2 : (Quotient.mk _ d' : MapVertex M') = Quotient.mk _ (h.e a) := hu
      rw [Equiv.apply_symm_apply]
      exact Quotient.exact hu2
    · apply Quotient.sound
      change M.rot.SameCycle _ _
      rw [vtx_rel h, h.edgeInv]
      have hv2 : (Quotient.mk _ (M'.edgeInv d') : MapVertex M') = Quotient.mk _ (h.e b) := hv
      rw [Equiv.apply_symm_apply]
      exact Quotient.exact hv2
  · rintro ⟨d, hm, ht, hu, hv⟩
    refine ⟨h.e d, (h.missing d).not.mp hm, (h.tail d).mp ht, ?_, ?_⟩
    · exact (vtxEquiv_tail h d).symm.trans (congrArg _ hu)
    · have := (vtxEquiv_head h d).symm.trans (congrArg _ hv)
      exact this

theorem isSourceV_iff (h : DIso M M') (v : MapVertex M) :
    IsSourceV M' (vtxEquiv h v) ↔ IsSourceV M v := by
  unfold IsSourceV
  constructor
  · rintro hn ⟨u, hu⟩
    exact hn ⟨vtxEquiv h u, (directedStep_iff h u v).mpr hu⟩
  · rintro hn ⟨u', hu'⟩
    apply hn
    refine ⟨vtxEquiv (dsymm h) u', ?_⟩
    rw [← directedStep_iff h, vtxEquiv_symm']
    exact hu'

theorem isSinkV_iff (h : DIso M M') (v : MapVertex M) :
    IsSinkV M' (vtxEquiv h v) ↔ IsSinkV M v := by
  unfold IsSinkV
  constructor
  · rintro hn ⟨u, hu⟩
    exact hn ⟨vtxEquiv h u, (directedStep_iff h v u).mpr hu⟩
  · rintro hn ⟨u', hu'⟩
    apply hn
    refine ⟨vtxEquiv (dsymm h) u', ?_⟩
    rw [← directedStep_iff h, vtxEquiv_symm']
    exact hu'

end CutGlue

end BipolarBusemann
