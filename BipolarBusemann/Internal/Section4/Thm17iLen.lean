module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.MapWM
public import BipolarBusemann.Frozen.Maps.MapWM_mk
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen
public import BipolarBusemann.Frozen.Maps.dmapSetoid
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceOptionMapWM
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMapWM

/-!
# Boundary lengths of a class in `MapWM` and the slice increment (packet B10a-pre)

* `mapLeftLen`, `mapRightLen`: the boundary lengths `leftLen`, `rightLen` of a class, by `Quotient.lift`
  (they are invariant under `DIso`);
* `sliceIncr k : Option MapWM → ℤ`: `rightLen - leftLen - [k ≥ 1]` of a slice class (`0` on `none`);
  it is measurable for the discrete σ-algebra of `Option MapWM`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann DirectedDistances.PlanarMap

theorem leftLen_eq_of_diso {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)}
    {M' : DirectedMapWithMissing (Fin N')} (h : DIso M M') : leftLen M = leftLen M' := by
  unfold leftLen
  exact Nat.card_congr (h.e.subtypeEquiv fun x => by rw [h.outer, h.missing, h.tail])

theorem rightLen_eq_of_diso {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)}
    {M' : DirectedMapWithMissing (Fin N')} (h : DIso M M') : rightLen M = rightLen M' := by
  unfold rightLen
  exact Nat.card_congr (h.e.subtypeEquiv fun x => by rw [h.outer, h.missing, h.tail])

/-- The left boundary length of a class in `MapWM`. -/
def mapLeftLen (c : MapWM) : ℕ :=
  Quotient.lift (s := Setoid.comap
    (Subtype.val : {M : Σ N : ℕ, DirectedMapWithMissing (Fin N) //
      M.2.toCombinatorialMap.IsPlanar ∧ M.2.IsAcyclic} → Σ N : ℕ, DirectedMapWithMissing (Fin N))
    dmapSetoid) (fun M => leftLen M.1.2) (fun _ _ h => by
      obtain ⟨e⟩ := h
      exact leftLen_eq_of_diso e) c

/-- The right boundary length of a class in `MapWM`. -/
def mapRightLen (c : MapWM) : ℕ :=
  Quotient.lift (s := Setoid.comap
    (Subtype.val : {M : Σ N : ℕ, DirectedMapWithMissing (Fin N) //
      M.2.toCombinatorialMap.IsPlanar ∧ M.2.IsAcyclic} → Σ N : ℕ, DirectedMapWithMissing (Fin N))
    dmapSetoid) (fun M => rightLen M.1.2) (fun _ _ h => by
      obtain ⟨e⟩ := h
      exact rightLen_eq_of_diso e) c

theorem mapLeftLen_mk {N : ℕ} (M : DirectedMapWithMissing (Fin N))
    (h : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) : mapLeftLen (MapWM.mk M h) = leftLen M := rfl

theorem mapRightLen_mk {N : ℕ} (M : DirectedMapWithMissing (Fin N))
    (h : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) : mapRightLen (MapWM.mk M h) = rightLen M := rfl

/-- The increment of a Busemann function across the slice `G_k`: `rightLen - leftLen - [k ≥ 1]`. -/
def sliceIncr (k : ℤ) : Option MapWM → ℤ
  | none => 0
  | some c => (mapRightLen c : ℤ) - mapLeftLen c - (if 1 ≤ k then 1 else 0)

theorem measurable_sliceIncr (k : ℤ) : Measurable (sliceIncr k) := fun _ _ => trivial

end BipolarBusemann.Internal.Section4

end
