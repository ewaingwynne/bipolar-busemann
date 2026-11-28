module

public import Mathlib
public import BipolarBusemann.Internal.Section4.QBusFin

/-!
# QB1: almost sure existence and uniqueness of Busemann functions along a boundary (packet QB1)

For a quadrant walk `ζ` with law `IsQuadrantLaw W 0 μ`, almost surely, for both XDP kinds, every index
set `K ∋ 0` and every family `u` of vertices on the right boundary (`eastVtx`) or on the left boundary
(`leftBdyVtx`) of the quadrant map, in the quiver `HalfPlane ζ`:

* an admissible sequence exists (the cut vertices `qbSeq ζ`; `IsBusemann` is not vacuous);
* a unique Busemann function exists.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- Deterministic form: existence of an admissible sequence and a unique Busemann function. -/
theorem qb_existsUnique_isBusemann {ζ : ℕ → Step} (hg : QbGood ζ) (X : XDPKind) (K : Set ℤ)
    (h0 : (0 : ℤ) ∈ K) (u : ℤ → HalfPlane ζ) (hu : ∀ k ∈ K, QbCreated ζ (hpNat (u k))) :
    (∃ w : ℕ+ → HalfPlane ζ, Admissible K u w) ∧
      ∃! U : K → ℤ, IsBusemann (V := HalfPlane ζ) X K h0 u U :=
  ⟨⟨qbSeq ζ, qb_admissible hg hu⟩, _, qb_isBusemann hg X K h0 u hu,
    fun _ hU' => qb_isBusemann_unique (qb_admissible hg hu) hU' (qb_isBusemann hg X K h0 u hu)⟩

/-- **QB1, right boundary.** Almost surely, for every family of right-boundary vertices of the
quadrant map: an admissible sequence exists and the Busemann function exists and is unique. -/
theorem ae_qb_existsUnique_east (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → HalfPlane ζ),
      (∀ k ∈ K, ∃ i, eastVtx ζ i = some (hpNat (u k))) →
        (∃ w : ℕ+ → HalfPlane ζ, Admissible K u w) ∧
          ∃! U : K → ℤ, IsBusemann (V := HalfPlane ζ) X K h0 u U := by
  filter_upwards [ae_qbGood W hμ] with ζ hg X K h0 u hu
  exact qb_existsUnique_isBusemann hg X K h0 u fun k hk => by
    obtain ⟨i, hi⟩ := hu k hk; exact qbCreated_eastVtx hi

/-- **QB1, left boundary.** Almost surely, for every family of left-boundary vertices of the quadrant
map: an admissible sequence exists and the Busemann function exists and is unique. -/
theorem ae_qb_existsUnique_left (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → HalfPlane ζ),
      (∀ k ∈ K, ∃ i, leftBdyVtx ζ i = some (hpNat (u k))) →
        (∃ w : ℕ+ → HalfPlane ζ, Admissible K u w) ∧
          ∃! U : K → ℤ, IsBusemann (V := HalfPlane ζ) X K h0 u U := by
  filter_upwards [ae_qbGood W hμ] with ζ hg X K h0 u hu
  exact qb_existsUnique_isBusemann hg X K h0 u fun k hk => by
    obtain ⟨i, hi⟩ := hu k hk; exact qbCreated_leftBdyVtx hi

end BipolarBusemann.Internal.Section4

end
