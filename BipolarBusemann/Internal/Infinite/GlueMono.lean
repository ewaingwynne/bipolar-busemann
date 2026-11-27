module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.EmbRun

/-!
# `glue_mono`: vertex coincidence persists for earlier starts (packet LL-B1)

If two edge endpoints coincide as vertices of the stage maps started at `a`, they coincide as vertices
of the stage maps started at every earlier `a' ≤ a`.  The converse is not claimed here.
-/

@[expose] public section

namespace BipolarBusemann

open KState

theorem endId_eq_edge_ends (ζ : ℕ → Step) {k n : ℕ} (h : k ≤ n) (σ : Bool) :
    endId ζ k σ = if σ then ((stageN ζ n).edge (lamId ζ k)).head
      else ((stageN ζ n).edge (lamId ζ k)).tail := by
  have := stageN_edge_ends ζ h (lamId_lt ζ k)
  unfold endId
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    rw [this.1]; rfl
  · simp only [if_true]
    rw [this.2]; rfl

/-- The embedding of the run `ζ` into the run `ζ'` (started `δ` steps earlier), together with the
compatibility of the vertex map with the endpoint ids of the active edges. -/
theorem embed_run {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) (n : ℕ) :
    ∃ π ψ : ℕ → ℕ, Emb (stageN ζ n) (stageN ζ' (δ + n)) π ψ ∧
      (∀ t ≤ n, π (lamId ζ t) = lamId ζ' (δ + t)) ∧
      ∀ t ≤ n, ∀ σ : Bool, endId ζ' (δ + t) σ = ψ (endId ζ t σ) := by
  obtain ⟨π, ψ, hE, hlam⟩ := Emb.run δ hζ n
  refine ⟨π, ψ, hE, hlam, fun t ht σ => ?_⟩
  have hlt := lamId_lt ζ t
  have hlt' : lamId ζ t < (stageN ζ n).E.length := lt_of_lt_of_le hlt (stageN_E_mono ζ ht)
  rw [endId_eq_edge_ends ζ' (show δ + t ≤ δ + n by omega) σ,
    endId_eq_edge_ends ζ ht σ, ← hlam t ht]
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    exact hE.tail _ hlt'
  · simp only [if_true]
    exact hE.head _ hlt'

theorem endId_embed {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) (n : ℕ) :
    ∃ ψ : ℕ → ℕ, ∀ t ≤ n, ∀ σ : Bool, endId ζ' (δ + t) σ = ψ (endId ζ t σ) := by
  obtain ⟨π, ψ, _, _, h⟩ := embed_run δ hζ n
  exact ⟨ψ, h⟩

theorem shiftSeq_shift (ξ : ℤ → Step) {a a' : ℤ} (h : a' ≤ a) (n : ℕ) :
    shiftSeq ξ a' ((a - a').toNat + n) = shiftSeq ξ a n := by
  unfold shiftSeq
  congr 1
  omega

/-- **`glue_mono`.**  Vertex coincidence at the start `a` persists for every earlier start `a' ≤ a`:
if the endpoints `(j, σ)` and `(j', σ')` of two edges are the same vertex of the stage maps started at
`a`, they are the same vertex of the stage maps started at `a'`.  (The converse fails in general
for the stage maps themselves: vertices are only glued as more of the past is added.) -/
theorem glue_mono (ξ : ℤ → Step) (a a' : ℤ) (h : a' ≤ a) (j j' : ℤ) (hj : a ≤ j) (hj' : a ≤ j')
    (σ σ' : Bool)
    (h0 : endId (shiftSeq ξ a) (j - a).toNat σ = endId (shiftSeq ξ a) (j' - a).toNat σ') :
    endId (shiftSeq ξ a') (j - a').toNat σ = endId (shiftSeq ξ a') (j' - a').toNat σ' := by
  obtain ⟨ψ, hψ⟩ := endId_embed (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a') (a - a').toNat
    (shiftSeq_shift ξ h) (max (j - a).toNat (j' - a).toNat)
  have e1 : (j - a').toNat = (a - a').toNat + (j - a).toNat := by omega
  have e2 : (j' - a').toNat = (a - a').toNat + (j' - a).toNat := by omega
  rw [e1, e2, hψ _ (le_max_left _ _), hψ _ (le_max_right _ _), h0]

end BipolarBusemann

end
