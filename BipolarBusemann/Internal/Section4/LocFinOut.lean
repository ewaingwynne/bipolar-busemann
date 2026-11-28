module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45BallFrozen
public import BipolarBusemann.Internal.Section4.SliceFactorFinal
public import BipolarBusemann.Internal.Section4.BR2QAe

/-!
# Finite out-degrees of `M_{0,∞}` from the walk recurrence

* `edge_lt_of_frozen_tail`: an edge whose initial vertex `v` is frozen at stage `k0` is an edge of
  `stageN ζ k0` (a frozen vertex gets no new out-edge).
* `locFinOut_of_recurrence`: `LocFinOut ζ` from the recurrence hypotheses on `ζ`.
* `ae_locFinOut_shift`, `ae_locFinOut`: the almost-sure forms.
* `slices_determined_of_rigid'`: `slices_determined_of_rigid_locFin` with `hLF` discharged.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant KState

/-- A frozen vertex gets no new out-edge: if `v` is frozen at stage `k0` and `e` has initial vertex `v`,
then `e` is already an edge of `stageN ζ k0`. -/
theorem edge_lt_of_frozen_tail (ζ : ℕ → Step) {k0 v e : ℕ} (hfz : p41Fz (stageN ζ k0) v)
    (he : edgeEnd ζ e false = some v) : e < (stageN ζ k0).E.length := by
  obtain ⟨N, hN⟩ := p41_edge_exists he
  have hK : e < (stageN ζ (max N k0)).E.length :=
    lt_of_lt_of_le hN (KState.stageN_E_mono ζ (le_max_left _ _))
  have h1 := (edgeEnd_tail_eq ζ hK).symm.trans he
  have h2 : (stageN ζ (max N k0)).vt (2 * e) = v := by
    have h3 := Option.some.inj h1
    simpa [KState.vt] using h3
  have := p41_dart_stageN ζ (le_max_right N k0) hfz (by omega) h2
  omega

/-- The out-edges of `v` are among the edges of `stageN ζ k0` when `v` is frozen at `k0`. -/
theorem outEdges_subset_of_frozen (ζ : ℕ → Step) {k0 v : ℕ} (hfz : p41Fz (stageN ζ k0) v) :
    {e : ℕ | edgeEnd ζ e false = some v} ⊆ {e | e < (stageN ζ k0).E.length} :=
  fun _ he => edge_lt_of_frozen_tail ζ hfz he

/-- **Finite out-degrees from the recurrence hypotheses.** -/
theorem locFinOut_of_recurrence {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) : LocFinOut ζ := by
  intro v
  by_cases hv : ∃ e, edgeEnd ζ e false = some v
  · obtain ⟨e0, he0⟩ := hv
    obtain ⟨kv, -, hv0⟩ := root_vertex_lt he0
    obtain ⟨k0, hk0⟩ := bvf_frozen hL hR (∅ : Set ℕ) hv0 0
    have hfz : p41Fz (stageN ζ k0) v := hk0 v rfl
    exact (Set.finite_lt_nat _).subset (outEdges_subset_of_frozen ζ hfz)
  · exact Set.finite_empty.subset fun e he => absurd he (fun h => hv ⟨e, h⟩)

/-- Almost surely, `LocFinOut` holds for every shift. -/
theorem ae_locFinOut_shift (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, LocFinOut (shiftSeq ξ n) := by
  filter_upwards [ae_goodSeq_all W] with ξ hG n
  obtain ⟨hL, hR⟩ := hG n
  exact locFinOut_of_recurrence hL hR

/-- Almost surely, `LocFinOut (shiftSeq ξ 0)`. -/
theorem ae_locFinOut (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, LocFinOut (shiftSeq ξ 0) := by
  filter_upwards [ae_locFinOut_shift W] with ξ h using h 0

/-- `slices_determined_of_rigid_locFin` with `hLF` discharged for the law `W.lawZ`. -/
theorem slices_determined_of_rigid' (W : Weights) (X : XDPKind) (left : Bool)
    (Good : (ℕ → Step) → Prop)
    (hgood : ∀ᵐ ξ ∂W.lawZ, Good (shiftSeq ξ 0))
    (hgoodGeod : ∀ ζ, Good ζ → ∀ k : ℤ, ∃ x p, xk ζ k = some x ∧ IsQMostGeodesic left X ζ x p ∧
      ∀ p', IsQMostGeodesic left X ζ x p' → p' = p)
    (hrigR : ∀ {ζ ζ' : ℕ → Step}, Good ζ → Good ζ' → ∀ {m m' : ℤ},
      qSideMap left X false ζ m = qSideMap left X false ζ' m' → ∀ d : ℕ,
        sliceG left X ζ (m + 1 + d) = sliceG left X ζ' (m' + 1 + d))
    (hrigL : ∀ {ζ ζ' : ℕ → Step}, Good ζ → Good ζ' → ∀ {m m' : ℤ},
      qSideMap left X true ζ m = qSideMap left X true ζ' m' → ∀ d : ℕ,
        sliceG left X ζ (m - d) = sliceG left X ζ' (m' - d)) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) :=
  slices_determined_of_rigid_locFin X left Good (ae_locFinOut W) hgood hgoodGeod hrigR hrigL

end BipolarBusemann.Internal.Section4
