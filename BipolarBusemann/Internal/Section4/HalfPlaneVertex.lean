module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HalfPlaneInjFace
public import BipolarBusemann.Internal.Infinite.GlueMono
public import BipolarBusemann.Frozen.Infinite.Vtx

/-!
# Half-plane dictionary: the vertices (packet BH1)

`endId_eq_iff_glue`: the vertex ids of the half-plane map `M_{n,∞}` are exactly the `Glue`-classes of the
plane restricted to the times `≥ n`: two endpoints `(n + k, σ)` and `(n + k', σ')` have the same id in
`M_{n,∞}` iff they are glued in the whole plane.  The proof is deterministic: it holds for every `ξ`.

The hard direction is injectivity of the vertex map `ψ` of the embedding of the stage `m_{n,n+N}` into
`m_{a,n+N}`, `a ≤ n` (`EmbV`); the other direction is `glue_mono`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem EmbV.step {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : EmbV s S π ψ)
    (t : Step) :
    ∃ π' ψ', EmbV (s.step t) (S.step t) π' ψ' ∧ ∀ e < s.E.length, π' e = π e := by
  cases t with
  | east => exact EmbV.stepEast hs hS h
  | face x y => exact EmbV.stepFace hs hS h x y

/-- The embedding of whole runs, with the injectivity invariant. -/
theorem EmbV.run {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) :
    ∀ n, ∃ π ψ, EmbV (stageN ζ n) (stageN ζ' (δ + n)) π ψ ∧
      ∀ t ≤ n, π (lamId ζ t) = lamId ζ' (δ + t) := by
  intro n
  induction n with
  | zero =>
    refine ⟨_, _, EmbV.init (good_stageN ζ' δ), fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    simp [lamId, stageN, KState.init, active]
  | succ n ih =>
    obtain ⟨π, ψ, hE, hlam⟩ := ih
    have hs := good_stageN ζ n
    have hS := good_stageN ζ' (δ + n)
    obtain ⟨π', ψ', hE', hold⟩ := EmbV.step hs hS hE (ζ n)
    have e1 : stageN ζ' (δ + (n + 1)) = (stageN ζ' (δ + n)).step (ζ n) := by
      rw [← hζ n]; rfl
    refine ⟨π', ψ', ?_, fun t ht => ?_⟩
    · rw [e1]; exact hE'
    · by_cases htn : t ≤ n
      · have hlt : lamId ζ t < (stageN ζ n).E.length :=
          lt_of_lt_of_le (lamId_lt ζ t) (stageN_E_mono ζ htn)
        rw [hold _ hlt, hlam t htn]
      · obtain rfl : t = n + 1 := by omega
        have hw' := (good_stageN ζ (n + 1)).inv.wf
        have := hE'.emb.active_eq hw'
        show π' (stageN ζ (n + 1)).active = (stageN ζ' (δ + (n + 1))).active
        rw [e1]
        exact this.symm

end KState

open KState

/-- The vertex ids of the half-plane map are injective along the embedding into an earlier start. -/
theorem endId_eq_of_embed (ζ ζ' : ℕ → Step) (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) (k k' : ℕ)
    (σ σ' : Bool) (h : endId ζ' (δ + k) σ = endId ζ' (δ + k') σ') :
    endId ζ k σ = endId ζ k' σ' := by
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run δ hζ (max k k')
  have key : ∀ t ≤ max k k', ∀ τ : Bool, endId ζ' (δ + t) τ = ψ (endId ζ t τ) ∧
      endId ζ t τ < (stageN ζ (max k k')).nv := by
    intro t ht τ
    have hlt := lamId_lt ζ t
    have hlt' : lamId ζ t < (stageN ζ (max k k')).E.length :=
      lt_of_lt_of_le hlt (stageN_E_mono ζ ht)
    have hwf := (good_stageN ζ (max k k')).inv.wf
    have hvl := hwf.edge_lt hlt'
    rw [endId_eq_edge_ends ζ' (show δ + t ≤ δ + max k k' by omega) τ,
      endId_eq_edge_ends ζ ht τ, ← hlam t ht]
    cases τ
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨hV.emb.tail _ hlt', hvl.1⟩
    · simp only [if_true]
      exact ⟨hV.emb.head _ hlt', hvl.2⟩
  obtain ⟨h1, h1'⟩ := key k (le_max_left _ _) σ
  obtain ⟨h2, h2'⟩ := key k' (le_max_right _ _) σ'
  rw [h1, h2] at h
  exact hV.inj _ _ h1' h2' h

/-- The vertex ids of `M_{n,∞}` are the `Glue`-classes of the plane, for every two-sided sequence. -/
theorem endId_eq_iff_glue (ξ : ℤ → Step) (n : ℤ) (k k' : ℕ) (σ σ' : Bool) :
    endId (shiftSeq ξ n) k σ = endId (shiftSeq ξ n) k' σ' ↔
      Glue ξ (n + k, σ) (n + k', σ') := by
  constructor
  · intro h
    refine ⟨n, by simp, ?_⟩
    simpa using h
  · rintro ⟨a, ha, h⟩
    simp only at ha h
    have hk : (n + k : ℤ) - a ≥ 0 := by
      have := le_min_iff.mp ha; omega
    by_cases han : a ≤ n
    · have e1 : ((n + k : ℤ) - a).toNat = (n - a).toNat + k := by omega
      have e2 : ((n + k' : ℤ) - a).toNat = (n - a).toNat + k' := by omega
      rw [e1, e2] at h
      exact endId_eq_of_embed (shiftSeq ξ n) (shiftSeq ξ a) (n - a).toNat
        (fun i => shiftSeq_shift ξ han i) k k' σ σ' h
    · have han' : n ≤ a := by omega
      have := glue_mono ξ a n han' (n + k) (n + k') (by have := le_min_iff.mp ha; omega)
        (by have := le_min_iff.mp ha; omega) σ σ' h
      simpa using this

end BipolarBusemann

end
