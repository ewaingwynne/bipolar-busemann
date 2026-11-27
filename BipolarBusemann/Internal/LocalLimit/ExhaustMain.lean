/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.ExhaustDet
public import BipolarBusemann.Internal.LocalLimit.ExhaustSel
public import BipolarBusemann.Internal.LocalLimit.ExhaustOsc
public import BipolarBusemann.Internal.LocalLimit.BallExhaust

/-!
# Almost sure exhaustion and the unconditional corollaries (packet LL-B3b)

* `vertexExh_of_oscZ`: on the oscillation event `OscZ ξ` (2.10), `VertexExh ξ` holds;
* `ae_vertexExh`: `∀ᵐ ξ ∂W.lawZ, VertexExh ξ`;
* `tendsto_lawZ_GEv`: `W.lawZ (GEv K r) → 1` as `K → ∞`;
* `ae_ballOfPlane_ne_none`: `∀ᵐ ξ ∂W.lawZ, ballOfPlane ξ 0 ≠ none`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace BipolarBusemann

namespace Internal.LocalLimit.Exhaust

open Ball

/-- On the oscillation event (2.10), every endpoint of every edge is interior in some stage. -/
theorem vertexExh_of_oscZ {ξ : ℤ → Step} (h : OscZ ξ) : VertexExh ξ := by
  intro t σ
  obtain ⟨a₀, i, j, ha, hti, hij, H1, H2, H3, H4⟩ := exists_times (fun u => (Zwalk ξ u).1)
    (fun u => (Zwalk ξ u).2) h.infL_neg h.infR_neg h.infL_pos h.infR_pos t
  refine ⟨a₀, (j - a₀).toNat, by omega, by omega, ?_⟩
  exact vertexExh_of_times ξ σ ha hti hij H1 H2 H3 H4

/-- **Almost sure exhaustion**: every endpoint of every edge is eventually off the outer cycle. -/
theorem ae_vertexExh (W : Weights) : ∀ᵐ ξ ∂W.lawZ, VertexExh ξ := by
  filter_upwards [ae_oscZ W] with ξ h using vertexExh_of_oscZ h

instance instIsProbabilityMeasureLawZ (W : Weights) : IsProbabilityMeasure W.lawZ := by
  unfold Weights.lawZ; infer_instance

/-- `P(G_{K,r}) → 1` as `K → ∞` (paper §2.3 / design LL-B3). -/
theorem tendsto_lawZ_GEv (W : Weights) (r : ℕ) :
    Tendsto (fun K : ℕ => W.lawZ (GEv K r)) atTop (𝓝 1) :=
  tendsto_measure_GEv (ae_vertexExh W) r

/-- The whole-plane map `(M_{-∞,∞}, λ_0)` exists almost surely. -/
theorem ae_ballOfPlane_ne_none (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ballOfPlane ξ 0 ≠ none := by
  filter_upwards [ae_vertexExh W] with ξ h
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh h
  rw [hx]; exact Option.some_ne_none x

end Internal.LocalLimit.Exhaust

end BipolarBusemann

end
