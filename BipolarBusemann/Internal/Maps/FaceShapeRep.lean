module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# Start of the surjectivity induction for `Rep n ℓ r` (packet K2)

For `M ∈ Rep n ℓ r` the external `faceSucc`-cycle is a forward run of length `ℓ` (from the source to the
sink; the left boundary path) followed by a backward run of length `r` (from the sink back to the
source; the reversed right boundary path); every face has a forward run of length `a ≥ 1` and a
backward run of length `c ≥ 1` and the frozen `faceType` of its darts is `(c, a)`, i.e. (number of
backward darts, number of forward darts).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace FaceShape

open CycleChanges

/-- The external cycle of a representative of `M_{n,ℓ,r}`: forward run of length `ℓ` from the source
to the sink, then backward run of length `r`. -/
theorem rep_outer_shape {n ℓ r : ℕ} (M : Rep n ℓ r) {s t : MapVertex M.1} (hs : IsSourceV M.1 s)
    (ht : IsSinkV M.1 t) :
    ∃ y, M.1.IsOuter y ∧ Shape M.1.toCombinatorialMap.faceSucc M.1.tail y ℓ r ∧ 0 < ℓ ∧ 0 < r ∧
      dartTailVertex M.1 y = s ∧
      dartHeadVertex M.1 ((M.1.toCombinatorialMap.faceSucc)^[ℓ - 1] y) = t := by
  obtain ⟨hB, hl, hr⟩ := M.2
  obtain ⟨y, a, c, hout, hsh, hys, hyt, ha, hc⟩ := outer_shape hB hs ht
  obtain rfl : a = ℓ := ha.trans hl
  obtain rfl : c = r := hc.trans hr
  exact ⟨y, hout, hsh, hsh.1, hsh.2.1, hys, hyt⟩

/-- Existence of the poles of a representative, so that `rep_outer_shape` applies. -/
theorem rep_exists_poles {n ℓ r : ℕ} (M : Rep n ℓ r) :
    ∃ s t : MapVertex M.1, IsSourceV M.1 s ∧ IsSinkV M.1 t :=
  by
    obtain ⟨s, hs, -⟩ := M.2.1.exists_source
    obtain ⟨t, ht, -⟩ := M.2.1.exists_sink
    exact ⟨s, t, hs, ht⟩

/-- Face types of faces of a representative: `(c, a)` for a face with forward run `a` and backward
run `c`; the external face has type `(r, ℓ)`. -/
theorem rep_faceType {n ℓ r : ℕ} (M : Rep n ℓ r) (d : Fin (2 * n)) :
    ∃ y a c, M.1.toCombinatorialMap.faceSucc.SameCycle d y ∧
      Shape M.1.toCombinatorialMap.faceSucc M.1.tail y a c ∧ 0 < a ∧ 0 < c ∧
      faceType M.1 M.2.1.noMissing d = (c, a) ∧ (M.1.IsOuter d → a = ℓ ∧ c = r) := by
  obtain ⟨y, a, c, hy, hsh, ha, hc, hty⟩ := face_type_shape M.2.1 d
  refine ⟨y, a, c, hy, hsh, ha, hc, hty, fun hd => ?_⟩
  obtain ⟨s, t, hs, ht⟩ := rep_exists_poles M
  obtain ⟨y', a', c', hout, hsh', -, -, hl, hr⟩ := outer_shape M.2.1 hs ht
  have e1 := faceType_eq_of_shape M.2.1.noMissing hsh' (d := d)
    ((outer_iff_sameCycle hout d).mp hd)
  rw [hty] at e1
  have h1 : c = c' ∧ a = a' := by simpa using e1
  obtain ⟨-, hl', hr'⟩ := M.2
  exact ⟨by rw [h1.2, hl, hl'], by rw [h1.1, hr, hr']⟩

end FaceShape

end BipolarBusemann
