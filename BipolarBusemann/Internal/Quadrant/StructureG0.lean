module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureBdy

/-!
# Quadrant map: almost-sure structure (packet G0)

Under a quadrant law `IsQuadrantLaw W 0 μ`, almost surely:

* `ae_no_missing_edges`: the quadrant map has no missing edges;
* `ae_unique_source`: `0 = λ̂_0^-` is a source (no active edge ends there, one starts there) and every
  other vertex is the terminal vertex of an active edge; `ae_no_sink`: every vertex has an
  outgoing edge;
* `ae_leftBdy`, `ae_rightBdy`: the left and right boundaries are infinite simple paths of active
  edges from the source, and `λ̂_0` is the first edge of the right boundary.

The walk statements (`L̂ → ∞`, `inf R̂ = -∞`, `τ_k^R < ∞`, infinitely many weak running minima) are in
`StructureWalk`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- Almost surely the quadrant map has no missing edges: every edge id created at some stage is an
active edge `λ_k`. -/
theorem ae_no_missing_edges (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ n e, e < (stageN ζ n).E.length → IsActiveEdge ζ e := by
  filter_upwards [ae_L_nonneg W hμ, ae_infinite_weakMin W hμ] with ζ hL hwm n e he
  exact isActiveEdge_of_lt hL hwm he

/-- Almost surely `λ̂_0^- = 0` is the unique source: it has an outgoing edge and no incoming active
edge, and every other vertex is the terminal vertex of an active edge. -/
theorem ae_unique_source (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, HasOut ζ 0 ∧ (∀ e, IsActiveEdge ζ e → edgeEnd ζ e true ≠ some 0) ∧
      ∀ v, (∃ k, v < (stageN ζ k).nv) → v ≠ 0 →
        ∃ e, IsActiveEdge ζ e ∧ edgeEnd ζ e true = some v := by
  filter_upwards [ae_L_nonneg W hμ, ae_infinite_weakMin W hμ] with ζ hL hwm
  exact ⟨source_hasOut ζ, fun e he => source_no_in ζ he, fun v hv hv0 => source_unique hL hwm hv hv0⟩

/-- Almost surely the quadrant map has no sink: every vertex has an outgoing active edge. -/
theorem ae_no_sink (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ v, (∃ k, v < (stageN ζ k).nv) → HasOut ζ v := by
  filter_upwards [ae_L_nonneg W hμ, ae_infinite_AB W hμ] with ζ hL hinf v hv
  exact no_sink hL hinf hv

/-- Almost surely the left boundary is an infinite simple path of active edges from the source. -/
theorem ae_leftBdy (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, leftBdyVtx ζ 0 = some 0 ∧
      (∀ i, ∃ e v w, ulEntry ζ i = some e ∧ IsActiveEdge ζ e ∧ leftBdyVtx ζ i = some v ∧
        leftBdyVtx ζ (i + 1) = some w ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w) ∧
      ∀ i i' v, leftBdyVtx ζ i = some v → leftBdyVtx ζ i' = some v → i = i' := by
  filter_upwards [ae_L_nonneg W hμ, ae_infinite_AB W hμ] with ζ hL hinf
  exact ⟨leftBdy_zero ζ, leftBdy_path hL hinf, fun i i' v h h' => leftBdy_inj hL hinf h h'⟩

/-- Almost surely the right boundary is an infinite simple path of active edges from the source,
whose first edge is `λ̂_0`. -/
theorem ae_rightBdy (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, eastVtx ζ 0 = some 0 ∧ lrEntry ζ 0 = some (lamId ζ 0) ∧
      (∀ i, ∃ e v w, lrEntry ζ i = some e ∧ IsActiveEdge ζ e ∧ eastVtx ζ i = some v ∧
        eastVtx ζ (i + 1) = some w ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w) ∧
      ∀ i i' v, eastVtx ζ i = some v → eastVtx ζ i' = some v → i = i' := by
  filter_upwards [ae_R_unbounded W hμ] with ζ hR
  exact ⟨eastVtx_zero ζ, lrEntry_zero ζ, rightBdy_path hR, fun i i' v h h' => rightBdy_inj hR h h'⟩

end BipolarBusemann.Internal.Quadrant

end
