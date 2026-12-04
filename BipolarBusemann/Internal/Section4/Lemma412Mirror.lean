module

public import Mathlib
public import BipolarBusemann.Internal.Mirror.Class
public import BipolarBusemann.Internal.Section4.Thm17iLen

/-!
# `lemma_4_12` (packet T6bF-pre), part 1: the mirror of a class in `MapWM`

`MapWM.mirror : MapWM → MapWM` is the class of the finite mirror `DirectedMapWithMissing.mirror` (the mirror keeps
`edgeInv`, `missing` and `tail`, and inverts `rot`; AUTO-28).  It is well defined on classes because the mirror
preserves planarity and acyclicity (DLQG1) and respects isomorphisms (`Mirror.dIso_mirror`).

* `MapWM.mirror_mirror`: an involution (`MapWM.mirrorEquiv`);
* `MapWM.measurable_mirror`, `MapWM.measurable_optionMap_mirror`: measurable (`MapWM` carries `⊤`);
* `mapLeftLen_mirror`, `mapRightLen_mirror`: the boundary lengths exchange.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The mirror of a representative. -/
def MapWM.mirrorRepr (M : {M : Σ N : ℕ, DirectedMapWithMissing (Fin N) //
      M.2.toCombinatorialMap.IsPlanar ∧ M.2.IsAcyclic}) :
    {M : Σ N : ℕ, DirectedMapWithMissing (Fin N) //
      M.2.toCombinatorialMap.IsPlanar ∧ M.2.IsAcyclic} :=
  ⟨⟨M.1.1, M.1.2.mirror⟩,
    (CombinatorialMap.isPlanar_mirror_iff _).2 M.2.1,
    (DirectedMapWithMissing.mirror_isAcyclic_iff M.1.2).2 M.2.2⟩

/-- The mirror of a class: reflect the map (swap left and right), keeping the orientation of the edges. -/
def MapWM.mirror (c : MapWM) : MapWM :=
  Quotient.map (sa := Setoid.comap
      (Subtype.val : {M : Σ N : ℕ, DirectedMapWithMissing (Fin N) //
        M.2.toCombinatorialMap.IsPlanar ∧ M.2.IsAcyclic} → Σ N : ℕ, DirectedMapWithMissing (Fin N))
      dmapSetoid)
    (sb := Setoid.comap
      (Subtype.val : {M : Σ N : ℕ, DirectedMapWithMissing (Fin N) //
        M.2.toCombinatorialMap.IsPlanar ∧ M.2.IsAcyclic} → Σ N : ℕ, DirectedMapWithMissing (Fin N))
      dmapSetoid)
    MapWM.mirrorRepr (fun _ _ h => by
      obtain ⟨e⟩ := h
      exact ⟨Mirror.dIso_mirror e⟩) c

theorem MapWM.mirror_mk {N : ℕ} (M : DirectedMapWithMissing (Fin N))
    (h : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) :
    (MapWM.mk M h).mirror = MapWM.mk M.mirror
      ⟨(CombinatorialMap.isPlanar_mirror_iff _).2 h.1,
        (DirectedMapWithMissing.mirror_isAcyclic_iff M).2 h.2⟩ := rfl

/-- The mirror is an involution on classes. -/
theorem MapWM.mirror_mirror (c : MapWM) : c.mirror.mirror = c := by
  induction c using Quotient.inductionOn with
  | _ M =>
    obtain ⟨⟨N, M⟩, h⟩ := M
    change Quotient.mk _ _ = Quotient.mk _ _
    refine Quotient.sound ?_
    change Nonempty (DIso (DirectedMapWithMissing.mirror (DirectedMapWithMissing.mirror M)) M)
    rw [DirectedMapWithMissing.mirror_mirror]
    exact ⟨{ e := Equiv.refl _
             edgeInv := fun d => rfl
             rot := fun d => rfl
             missing := fun d => Iff.rfl
             tail := fun d => Iff.rfl
             outer := fun d => Iff.rfl }⟩

/-- The mirror as an involutive equivalence of `MapWM`. -/
def MapWM.mirrorEquiv : MapWM ≃ MapWM where
  toFun := MapWM.mirror
  invFun := MapWM.mirror
  left_inv := MapWM.mirror_mirror
  right_inv := MapWM.mirror_mirror

/-- `MapWM` carries the discrete σ-algebra, so every function out of it is measurable. -/
theorem MapWM.measurable_mirror : Measurable MapWM.mirror := fun _ _ => trivial

theorem MapWM.measurable_optionMap_mirror : Measurable (Option.map MapWM.mirror) := fun _ _ => trivial

theorem MapWM.mirror_injective : Function.Injective MapWM.mirror := MapWM.mirrorEquiv.injective

theorem MapWM.optionMap_mirror_mirror (o : Option MapWM) :
    (o.map MapWM.mirror).map MapWM.mirror = o := by
  cases o <;> simp [MapWM.mirror_mirror]

namespace Internal.Section4

theorem mapLeftLen_mirror (c : MapWM) : mapLeftLen c.mirror = mapRightLen c := by
  induction c using Quotient.inductionOn with
  | _ M => exact Mirror.leftLen_mirror M.1.2

theorem mapRightLen_mirror (c : MapWM) : mapRightLen c.mirror = mapLeftLen c := by
  induction c using Quotient.inductionOn with
  | _ M => exact Mirror.rightLen_mirror M.1.2

end Internal.Section4

end BipolarBusemann

end

end
