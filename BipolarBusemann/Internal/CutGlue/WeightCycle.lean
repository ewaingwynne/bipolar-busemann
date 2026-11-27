/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.RestrictLemmas
public import BipolarBusemann.Frozen.Maps.faceCount

/-!
# Cycle bookkeeping for the face-count identity of the glue (packet CG10, part 1)

* `cycle_card_map`: an injective equivariant map between invariant sets carries the cycle of `x`
  onto the cycle of `f x`, so the number of elements of the cycle satisfying a predicate agrees;
* `ncard_cycMeet_union`: the number of cycles meeting a disjoint union of invariant sets;
* `faceType_faceSucc`, `faceCount_eq_ncard`: the face type is constant on faces, and the face count
  is the number of face cycles meeting the set of inner darts of the given type.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

namespace BipolarBusemann

namespace CutGlue

section Cycle

variable {X Y : Type*} [Finite X] [Finite Y] (σ : Equiv.Perm X) (τ : Equiv.Perm Y) (f : X → Y)
  (hf : Function.Injective f) (T : Set X) (hTinv : ∀ x ∈ T, σ x ∈ T)
  (hmap : ∀ x ∈ T, f (σ x) = τ (f x))

include hf hTinv hmap in
theorem cycle_card_map {x : X} (hx : x ∈ T) (P : X → Prop) (P' : Y → Prop)
    (hP : ∀ e ∈ T, P' (f e) ↔ P e) :
    Nat.card {e // σ.SameCycle x e ∧ P e} = Nat.card {y // τ.SameCycle (f x) y ∧ P' y} := by
  have hmem : ∀ e, σ.SameCycle x e → e ∈ T := fun e he => mem_of_sameCycle_inv σ T hTinv hx he
  have hcyc : ∀ e, σ.SameCycle x e → τ.SameCycle (f x) (f e) := by
    intro e he
    obtain ⟨n, hn⟩ := he.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hn
    have := (iter_map σ τ f T hTinv hmap n x hx).2
    rw [hn] at this
    exact ⟨n, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, ← this]⟩
  refine Nat.card_eq_of_bijective
    (fun e => ⟨f e.1, hcyc e.1 e.2.1, (hP e.1 (hmem e.1 e.2.1)).mpr e.2.2⟩) ⟨?_, ?_⟩
  · intro e e' h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  · rintro ⟨y, hy1, hy2⟩
    obtain ⟨n, hn⟩ := hy1.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hn
    obtain ⟨hT1, hT2⟩ := iter_map σ τ f T hTinv hmap n x hx
    have hs : σ.SameCycle x (σ^[n] x) :=
      ⟨n, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
    refine ⟨⟨σ^[n] x, hs, (hP _ hT1).mp (by rw [hT2, hn]; exact hy2)⟩, ?_⟩
    exact Subtype.ext (by simp only; rw [hT2, hn])

omit [Finite Y] in
theorem ncard_cycMeet_union {S S' : Set X} (hS : ∀ x ∈ S, σ x ∈ S)
    (hd : Disjoint S S') :
    (cycMeet σ (S ∪ S')).ncard = (cycMeet σ S).ncard + (cycMeet σ S').ncard := by
  have hu : cycMeet σ (S ∪ S') = cycMeet σ S ∪ cycMeet σ S' := by
    ext q
    simp only [cycMeet, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
  have hdis : Disjoint (cycMeet σ S) (cycMeet σ S') := by
    refine Set.disjoint_left.mpr ?_
    rintro q ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hc : σ.SameCycle x y := (cyc_mk_eq_iff _ _ _).mp hxy.symm
    exact Set.disjoint_left.mp hd (mem_of_sameCycle_inv σ S hS hx hc) hy
  rw [hu, Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _)]

end Cycle

section Faces

variable {N : ℕ}

theorem faceType_faceSucc (M : DirectedMapWithMissing (Fin N)) (hM : ∀ d, ¬ M.missing d)
    (d : Fin N) : faceType M hM (M.toCombinatorialMap.faceSucc d) = faceType M hM d := by
  unfold faceType
  have key : ∀ e, M.toCombinatorialMap.faceSucc.SameCycle (M.toCombinatorialMap.faceSucc d) e ↔
      M.toCombinatorialMap.faceSucc.SameCycle d e := fun e => Equiv.Perm.sameCycle_apply_left
  simp only [key]

theorem faceCount_eq_ncard (M : DirectedMapWithMissing (Fin N)) (hM : ∀ d, ¬ M.missing d)
    (a b : ℕ) :
    faceCount M hM a b =
      (cycMeet M.toCombinatorialMap.faceSucc {d | ¬ M.IsOuter d ∧ faceType M hM d = (a, b)}).ncard := by
  unfold faceCount
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
  constructor
  · rintro ⟨d, h1, h2⟩
    exact ⟨d, h2, h1⟩
  · rintro ⟨d, h2, h1⟩
    exact ⟨d, h1, h2⟩

end Faces

end CutGlue

end BipolarBusemann

end
