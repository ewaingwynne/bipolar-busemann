module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2SFinal
public import BipolarBusemann.Internal.Section4.BallDetH1CEast

/-!
# `h1`: the two-sided shift, and the piece `PrimeEdges ∪ ι '' left side` inside `M_{n,∞}` (packet H1B-F)

At an east time `n = τ_k`, `k ≥ 0`, the pieces `M̂'` and `ι '' (left side of q)` are glued along `β_n` *inside*
`M_{n,∞}`.  The map `M_{n,∞}` is the map `M_{0,∞}` of the shifted two-sided walk `shZ n ξ`, for which the time `0` is
a west time, so the gluing is clause 2 (`h2_of_good`) for the shifted walks.

* `shZ n ξ`: the two-sided walk shifted by `n`; `shiftSeq_shZ`; `measurePreserving_shZ`; `ae_all_shZ`.
* `tauK_zero`: `τ_0 = 0`.
* `side_subset_prime_zero`: at the time `0`, the closed left side of `β_0` consists of edges of `PrimeEdges ξ 0`.
* `piece_shift_eq`: **the glued piece of `M_{n,∞}` as a flagged restriction of `M_{0,∞}`**:
  `ballOfSub ζ' (PrimeEdges η 0 ∪ leftA η 0 q) ∅ (ι_η q₀) = ballOfSub ζ₀ (PrimeEdges ξ n ∪ leftA ξ n q)
  (consumedUL ξ n) (ι_ξ q₀)` for a two-sided walk `η` with `shiftSeq η 0 = shiftSeq ξ n` (`η = shZ n ξ`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Infrastructure.Walk Relation

/-- the two-sided walk shifted by `n` -/
def shZ (n : ℤ) (ξ : ℤ → Step) : ℤ → Step := fun i => ξ (n + i)

theorem shiftSeq_shZ (n a : ℤ) (ξ : ℤ → Step) : shiftSeq (shZ n ξ) a = shiftSeq ξ (n + a) := by
  funext i
  unfold shiftSeq shZ
  congr 1
  ring

theorem shiftSeq_shZ_zero (n : ℤ) (ξ : ℤ → Step) : shiftSeq (shZ n ξ) 0 = shiftSeq ξ n := by
  rw [shiftSeq_shZ, add_zero]

theorem shiftSeq_shZ_cast_zero (n : ℤ) (ξ : ℤ → Step) :
    shiftSeq (shZ n ξ) ((0 : ℕ) : ℤ) = shiftSeq ξ n := by
  rw [Nat.cast_zero, shiftSeq_shZ_zero]

/-- the two-sided shift preserves the law of the increments -/
theorem measurePreserving_shZ (W : Weights) (n : ℤ) : MeasurePreserving (shZ n) W.lawZ W.lawZ := by
  have hm : Measurable (shZ n) := Measurable.of_eval fun i => measurable_pi_apply (n + i)
  refine ⟨hm, ?_⟩
  conv_rhs => rw [Weights.lawZ]
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  classical
  have : (shZ n) ⁻¹' (Set.pi (↑s) t) =
      Set.pi (↑(s.image (fun i => n + i))) (fun j => t (j - n)) := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, shZ]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      rw [add_sub_cancel_left]; exact h i hi
    · intro h i hi
      have := h (n + i) ⟨i, hi, rfl⟩
      rwa [add_sub_cancel_left] at this
  rw [Weights.lawZ, this, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_image]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_sub_cancel_left]
  · intro i _ j _ h; simpa using h

/-- an almost sure property of the two-sided walk holds for all its shifts -/
theorem ae_all_shZ (W : Weights) {P : (ℤ → Step) → Prop} (h : ∀ᵐ ξ ∂W.lawZ, P ξ) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, P (shZ n ξ) :=
  ae_all_iff.2 fun n => (measurePreserving_shZ W n).quasiMeasurePreserving.ae h

theorem tauK_zero {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) : tauK ζ 0 = some 0 := by
  have := tauK_pos hR 0
  rwa [Nat.cast_zero, eta_zero] at this

variable {ξ η : ℤ → Step} {n : ℕ}

/-- at the time `0`, the edges of the closed left side of `β_0` are edges of `PrimeEdges η 0` -/
theorem side_subset_prime_zero (hc0 : CmpCtx η 0) :
    SideEdgesHalf (shiftSeq η 0) (betaEdgesHalf (shiftSeq η 0)) true ⊆ PrimeEdges η 0 := by
  intro e he
  have e0 : shiftSeq η ((0 : ℕ) : ℤ) = shiftSeq η 0 := by rw [Nat.cast_zero]
  rcases mem_sideEdgesHalf_true.1 he with hb | ⟨f, hf, hs⟩
  · have hb' : e ∈ betaEdgesHalf (shiftSeq η ((0 : ℕ) : ℤ)) := by rw [e0]; exact hb
    obtain ⟨k, rfl, -⟩ := betaEdgesHalf_lam hc0.hO hc0.hV hc0.hA hc0.h213 ⟨hc0.hL, hc0.hR⟩ hb'
    have := (side_iff_prime hc0 k).1 (by rw [e0]; exact he)
    rw [Nat.zero_add] at this
    rw [e0]
    exact this
  · have hs' : ∃ σ, faceSideHalf (shiftSeq η 0) e σ = some f := by
      rcases hs with hs | hs
      · exact ⟨false, hs⟩
      · exact ⟨true, hs⟩
    obtain ⟨σ, hσ⟩ := hs'
    obtain ⟨t, x, y, hz, hF, -⟩ := faceSide_origin _ hσ
    subst hF
    refine ⟨_, ⟨t + 1, by rw [e0]; exact hf, by rw [Nat.zero_add]⟩, σ, hσ⟩

/-- the dictionary of `η` at the time `0`, when `M(η)` is `M_{n,∞}` -/
theorem hatEdgeId_zero_lam (hη : shiftSeq η 0 = shiftSeq ξ (n : ℤ)) (a : ℕ) :
    hatEdgeId η 0 (lamId (Zhat (shiftSeq ξ (n : ℤ))) a) =
      lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) a) := by
  have h := hatEdgeId_lam η 0 a
  rw [Nat.cast_zero, hη, Nat.zero_add] at h
  exact h

/-- **The glued piece of `M_{n,∞}` as a flagged restriction of `M_{0,∞}` at an east time.** -/
theorem piece_shift_eq (hη : shiftSeq η 0 = shiftSeq ξ (n : ℤ)) (hc : CmpCtx ξ n) (hc0 : CmpCtx η 0)
    (hUR : (stageN (shiftSeq ξ 0) n).UR = [])
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    (hG0 : ZlGoodSeq (shiftSeq ξ 0))
    (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
    (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)
    (hroot : edgeEnd (shiftSeq η 0) (hatEdgeId η 0 (q 0)) false = some (endId (shiftSeq η 0) 0 false)) :
    ballOfSub (shiftSeq η 0) (PrimeEdges η 0 ∪ hatEdgeId η 0 ''
        SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∅ (hatEdgeId η 0 (q 0)) =
      ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ n ∪ leftA ξ n q) (consumedUL ξ n) (hatEdgeId ξ n (q 0)) := by
  have e0 : shiftSeq η ((0 : ℕ) : ℤ) = shiftSeq ξ (n : ℤ) := by rw [Nat.cast_zero, hη]
  obtain ⟨iq, hiq⟩ := (hq.2.1 0).1
  have hq0 : hatEdgeId ξ n (q 0) = lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) iq) := by
    rw [← hiq, hatEdgeId_lam]
  have hq0' : hatEdgeId η 0 (q 0) = lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) iq) := by
    rw [← hiq, hatEdgeId_zero_lam hη]
  have hlamP : ∀ i, lamId (shiftSeq ξ (n : ℤ)) i ∈ PrimeEdges η 0 ↔
      lamId (shiftSeq ξ 0) (n + i) ∈ PrimeEdges ξ n := by
    intro i
    have h1 := side_iff_prime hc0 i
    rw [e0, Nat.zero_add, hη] at h1
    exact h1.symm.trans (side_iff_prime hc i)
  have hlamA : ∀ i, lamId (shiftSeq ξ (n : ℤ)) i ∈ hatEdgeId η 0 ''
        SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true ↔
      lamId (shiftSeq ξ 0) (n + i) ∈ leftA ξ n q := by
    intro i
    constructor
    · rintro ⟨eh, heh, hEq⟩
      obtain ⟨a, rfl⟩ := sideEdges_active hg hq true eh heh
      rw [hatEdgeId_zero_lam hη] at hEq
      have hai := KState.lamId_inj _ hEq
      exact ⟨_, heh, by rw [hatEdgeId_lam, hai]⟩
    · rintro ⟨eh, heh, hEq⟩
      obtain ⟨a, rfl⟩ := sideEdges_active hg hq true eh heh
      rw [hatEdgeId_lam] at hEq
      have hai := KState.lamId_inj _ hEq
      exact ⟨_, heh, by rw [hatEdgeId_zero_lam hη]; congr 1; omega⟩
  rw [hq0, hq0', hη]
  refine ballOfSub_pieceE hc hUR hUL hG0 (fun i => ?_) ?_ Set.subset_union_left ?_ ?_ ?_
  · exact or_congr (hlamP i) (hlamA i)
  · intro e he
    have := side_subset_prime_zero hc0 (by rw [hη]; exact he)
    exact Or.inl this
  · rintro e (h | h)
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := leftA_hat hg hq h
      exact Or.inr ⟨_, by rw [hi, hatEdgeId_lam]⟩
  · have := hroot
    rwa [hq0', hη, endId_zero_false] at this
  · rw [← hq0]
    exact Or.inr ⟨q 0, mem_sideEdgesHalf_true.2 (Or.inl ⟨0, rfl⟩), rfl⟩

end BipolarBusemann.Internal.Section4

end
