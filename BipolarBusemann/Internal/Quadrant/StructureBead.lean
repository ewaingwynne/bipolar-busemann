module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureLemma38
public import BipolarBusemann.Internal.Quadrant.StructureCutXdp

/-!
# Lemma 3.8, second statement (packet G1)

If `A_n ∩ B_n` occurs, `n = m + 1 ≥ 1`, then the step `m` is `(1, -1)`, and the stage `m` (the map
`M̂_{0,n-1}`) is a finite bipolar map without missing edges, with source `0 = λ̂_0^-` and sink
`λ̂_n^-` (all other created vertices have an incoming and an outgoing edge of the stage).  Together
with the cut property (`StructureCutProp`) this identifies `M̂_{0,n-1}` as the submap of `M̂` between the
cut vertices `λ̂_0^-` and `λ̂_n^-`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- **Lemma 3.8, second statement** (deterministic form): structure of `M̂_{0,n-1}` when `A_n ∩ B_n`
holds, `n = m + 1`. -/
theorem lemma_3_8_second {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) :
    ζ m = Step.east ∧ (stageN ζ m).UR = [] ∧ (stageN ζ m).LL = [] ∧
      endId ζ (m + 1) false < (stageN ζ m).nv ∧
      (∀ e, e < (stageN ζ m).E.length →
        ((stageN ζ m).edge e).missing = false ∧ IsActiveEdge ζ e) ∧
      (∀ e, e < (stageN ζ m).E.length → ((stageN ζ m).edge e).head ≠ 0) ∧
      (∀ v, v < (stageN ζ m).nv → v ≠ 0 →
        ∃ e, e < (stageN ζ m).E.length ∧ ((stageN ζ m).edge e).head = v) ∧
      (∀ e, e < (stageN ζ m).E.length → ((stageN ζ m).edge e).tail ≠ endId ζ (m + 1) false) ∧
      (∀ v, v < (stageN ζ m).nv → v ≠ endId ζ (m + 1) false →
        ∃ e, e < (stageN ζ m).E.length ∧ ((stageN ζ m).edge e).tail = v) := by
  have hz : ζ m = Step.east := by simpa using step_east_of_quadA (n := m + 1) (by omega) hA
  have hUR : (stageN ζ m).UR = [] := by simpa using UR_nil_before_cut (n := m + 1) (by omega) hA
  have hLL := LL_nil hL m
  have hS := inv_stageN ζ m
  have hw := hS.wf
  have hq := qinv2_stageN ζ m
  have hc := endId_succ_east_nil hUR hz
  have hurV : KState.urV (stageN ζ m) = [endId ζ (m + 1) false] := by
    rw [hc]; simp [KState.urV, hUR]
  have hss := ssV_eq_zero hS hLL
  have hpres : ∀ e, e < (stageN ζ m).E.length → ((stageN ζ m).edge e).missing = false := by
    intro e he
    by_contra hm
    have hm' : ((stageN ζ m).edge e).missing = true := by simpa using hm
    rcases hq.miss e he hm' with h | h
    · rw [hUR] at h; simp at h
    · rw [hLL] at h; simp at h
  refine ⟨hz, hUR, hLL, ?_, fun e he => ⟨hpres e he, (isActiveEdge_iff ζ e).mpr ⟨m, he, hpres e he⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hc]; exact (hw.edge_lt (hw.lt _ (by simp [hw.active_mem]))).2
  · intro e he h0
    exact hS.src_pres e he (hpres e he) (by rw [hss, h0]; simp)
  · intro v hv hv0
    rcases hq.vin v hv with h | h
    · rw [hss] at h; simp at h; exact absurd h hv0
    · exact h
  · intro e he h0
    exact hS.snk_pres e he (hpres e he) (by rw [hurV, h0]; simp)
  · intro v hv hvc
    rcases hq.vout v hv with h | h
    · rw [hurV] at h; simp at h; exact absurd h hvc
    · exact h

/-- **Lemma 3.8, second statement** (almost surely): for every `n ≥ 1` with `A_n`. -/
theorem ae_lemma_3_8_second (W : Weights) {μ : MeasureTheory.Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ m : ℕ, ζ ∈ quadA (m + 1) →
      ζ m = Step.east ∧ (stageN ζ m).UR = [] ∧ (stageN ζ m).LL = [] ∧
        endId ζ (m + 1) false < (stageN ζ m).nv := by
  filter_upwards [ae_L_nonneg W hμ] with ζ hL m hA
  obtain ⟨h1, h2, h3, h4, -⟩ := lemma_3_8_second hL hA
  exact ⟨h1, h2, h3, h4⟩

/-- **Cut property** for the cut vertex `λ̂_n^-` of an `A_n ∩ B_n` time, `n = m + 1`: every directed
path in the quadrant map from a vertex of `M̂_{0,n-1}` to a vertex outside it passes through
`λ̂_n^-`. -/
theorem cut_property {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) {x y : HalfPlane ζ}
    (hx : hpNat x < (stageN ζ m).nv) (hy : (stageN ζ m).nv ≤ hpNat y) (r : Quiver.Path x y) :
    hpOf ζ (endId ζ (m + 1) false) ∈ r.vertices := by
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  rcases path_visits_cut hL hUR hz hB hx r with h | h
  · omega
  · exact h

/-- **Cut property** (almost surely, all cut times). -/
theorem ae_cut_property (W : Weights) {μ : MeasureTheory.Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ m : ℕ, ζ ∈ quadA (m + 1) → ζ ∈ quadB (m + 1) →
      ∀ x y : HalfPlane ζ, hpNat x < (stageN ζ m).nv → (stageN ζ m).nv ≤ hpNat y →
        ∀ r : Quiver.Path x y, hpOf ζ (endId ζ (m + 1) false) ∈ r.vertices := by
  filter_upwards [ae_L_nonneg W hμ] with ζ hL m hA hB x y hx hy r
  exact cut_property hL hA hB hx hy r

/-- **XDP additivity across a cut vertex** (almost surely, all cut times). -/
theorem ae_xdp_add_cut (W : Weights) {μ : MeasureTheory.Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ m : ℕ, ζ ∈ quadA (m + 1) → ζ ∈ quadB (m + 1) →
      ∀ (X : XDPKind) (x y : HalfPlane ζ), hpNat x < (stageN ζ m).nv → (stageN ζ m).nv ≤ hpNat y →
        X.dist x y = X.dist x (hpOf ζ (endId ζ (m + 1) false)) +
          X.dist (hpOf ζ (endId ζ (m + 1) false)) y := by
  filter_upwards [ae_L_nonneg W hμ] with ζ hL m hA hB X x y hx hy
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  exact xdp_dist_add_cut X hL hUR hz hB hx hy

/-- **Infinite paths visit the cut vertex** (almost surely, all cut times). -/
theorem ae_inf_path_visits_cut (W : Weights) {μ : MeasureTheory.Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ m : ℕ, ζ ∈ quadA (m + 1) → ζ ∈ quadB (m + 1) → ∀ x : ℕ,
      x < (stageN ζ m).nv → ∀ p : ℕ → ℕ, (∀ i, IsActiveEdge ζ (p i)) →
        (∀ i, edgeEnd ζ (p i) true = edgeEnd ζ (p (i + 1)) false) →
        edgeEnd ζ (p 0) false = some x →
        x = endId ζ (m + 1) false ∨ ∃ i, edgeEnd ζ (p i) true = some (endId ζ (m + 1) false) := by
  filter_upwards [ae_L_nonneg W hμ] with ζ hL m hA hB x hx p hp hch h0
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  exact inf_path_visits_cut hL hUR hz hB hx p hp hch h0

end BipolarBusemann.Internal.Quadrant

end
