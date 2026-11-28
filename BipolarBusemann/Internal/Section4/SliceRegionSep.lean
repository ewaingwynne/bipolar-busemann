module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRegionJordan

/-!
# Slice structure (packet SS): the slice region is separated from the common tail

For two infinite geodesics `p`, `q` from `x_{k-1}`, `x_k` that coincide after `θ`, the sum of the two geodesic
colourings of a late stage (`geod_stage_coloring_arc`) changes exactly across the edges of the two segments
`p[0, θ^-)`, `q[0, θ)`: the two paths leave the stage at the same edge of the common tail, so the contributions
of the tail cancel.

* `slice_stage_separation`: for a face `f` on the right of `p` and on the left of `q`, every late stage carries
  a function on darts that changes exactly across the two segments, is constant on recorded faces, is `1` on `f`
  and `0` on both sides of the first edges of the common tail.  This is the Jordan input of the finite model of
  the region (SFM): a chain of faces from `f` to a face touching the common tail crosses a segment.
* `ae_segments_edge_disjoint`, `ae_slice_stage_separation`: the almost sure forms for the q-most geodesics.

Not proved here (see the packet report): the finiteness of the region.  It needs in addition the values of the
colouring on the outer cycle (the arcs of `geod_stage_coloring_arc` differ by the part of the lower boundary
between `x_k` and `x_{k-1}`) and the induction over the creation times of the faces created after a fixed stage.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

theorem zmod2_ind_cancel {A1 A2 T : Prop}
    [Decidable (A1 ∨ T)] [Decidable (A2 ∨ T)] [Decidable (A1 ∨ A2)]
    (h1 : ¬ (A1 ∧ T)) (h2 : ¬ (A2 ∧ T)) (h3 : ¬ (A1 ∧ A2)) :
    ((if A1 ∨ T then 1 else 0 : ZMod 2) + (if A2 ∨ T then 1 else 0)) = if A1 ∨ A2 then 1 else 0 := by
  by_cases a1 : A1 <;> by_cases a2 : A2 <;> by_cases t : T <;> simp_all
  all_goals decide

open Classical in
/-- **Separation of the slice region from the common tail.**  Let `p`, `q` be infinite geodesics from the
boundary vertices `x_{k-1}`, `x_k` that coincide after `θ = (θ^-, θ)` and whose segments before `θ` share no
edge with the other path.  For a face `f` on the right of `p` and on the left of `q`, every late stage carries
a function `h` on darts that changes exactly across the edges of the two segments, is constant on the darts of
every recorded face, equals `1` on the darts of `f` and `0` on both darts of the first edges of the common
tail. -/
theorem slice_stage_separation {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ}
    {x x' : ℕ} {p q : ℕ → ℕ} (hx : xk ζ (k - 1) = some x) (hx' : xk ζ k = some x')
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2))
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t) (hd2 : ∀ s t, t < θ.2 → p s ≠ q t) {f : ℕ}
    (hf : f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) (m : ℕ) :
    ∀ᶠ K in atTop, ∃ h : ℕ → ZMod 2,
      (∀ d < 2 * (stageN ζ K).E.length, h d + h (d ^^^ 1) =
        if (∃ t < θ.1, p t = d / 2) ∨ (∃ t < θ.2, q t = d / 2) then 1 else 0) ∧
      (∀ D D' : Fin (2 * (stageN ζ K).E.length), D.1 ∉ (stageN ζ K).outerCycle →
        (phiOf (good_stageN ζ K)).SameCycle D D' → h D.1 = h D'.1) ∧
      (∀ d, faceIdOfDart (stageN ζ K) d = some f → h d = 1) ∧
      ∀ j ≤ m, h (2 * p (θ.1 + j)) = 0 ∧ h (2 * p (θ.1 + j) + 1) = 0 := by
  obtain ⟨⟨e₁, ⟨s₁, rfl⟩, f₁, hf₁, hr₁⟩, ⟨e₂, ⟨s₂, rfl⟩, f₂, hf₂, hr₂⟩⟩ := hf
  filter_upwards [geod_stage_coloring_arc hR hx hp (max s₁ (θ.1 + m)),
    geod_stage_coloring_arc hR hx' hq (max s₂ (θ.2 + m)), chain_color hr₁, chain_color hr₂,
    sliceFaceSide_eventually hf₁, sliceFaceSide_eventually hf₂] with K hKp hKq hc₁ hc₂ hs₁ hs₂
  simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at hs₁ hs₂
  obtain ⟨np, -, -, -, -, -, -, gp, hmp, hltp, hnp, -, -, -, -, hP1p, -, hP2p, hcolp⟩ := hKp
  obtain ⟨nq, -, -, -, -, -, -, gq, hmq, hltq, hnq, -, -, -, -, hP1q, -, hP2q, hcolq⟩ := hKq
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hpq : ∀ j, p (θ.1 + j) = q (θ.2 + j) := fun j => by
    have := hθ j; rwa [Nat.add_comm j, Nat.add_comm j] at this
  -- the two exits are at the same edge of the common tail
  have hJ : np - θ.1 = nq - θ.2 := by
    have h1 : θ.1 < np := by have := le_max_right s₁ (θ.1 + m); omega
    have h1' : θ.2 < nq := by have := le_max_right s₂ (θ.2 + m); omega
    have a : ¬ (θ.2 + (np - θ.1) < nq) := fun hh => by
      have := hltq _ hh
      rw [← hpq, show θ.1 + (np - θ.1) = np by omega] at this; omega
    have b : ¬ (θ.1 + (nq - θ.2) < np) := fun hh => by
      have := hltp _ hh
      rw [hpq, show θ.2 + (nq - θ.2) = nq by omega] at this; omega
    omega
  have hθp : θ.1 < np := by have := le_max_right s₁ (θ.1 + m); omega
  have hθq : θ.2 < nq := by have := le_max_right s₂ (θ.2 + m); omega
  have colP : StageCol (stageN ζ K) (good_stageN ζ K) (Set.range p) gp := by
    refine ⟨fun d hd hdP => ?_, hP2p⟩
    have h1 := hP1p d hd
    rw [ite_eq_right (fun hh => hdP (by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hh; exact ⟨j, hj⟩))] at h1
    exact (rcm_two_add_eq h1).symm
  have colQ : StageCol (stageN ζ K) (good_stageN ζ K) (Set.range q) gq := by
    refine ⟨fun d hd hdP => ?_, hP2q⟩
    have h1 := hP1q d hd
    rw [ite_eq_right (fun hh => hdP (by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hh; exact ⟨j, hj⟩))] at h1
    exact (rcm_two_add_eq h1).symm
  refine ⟨fun d => gp d + gq d + gp (2 * p 0) + gq (2 * q 0), fun d hd => ?_, fun D D' hD hDD => ?_,
    fun d hd => ?_, fun j hj => ?_⟩
  · have e1 := hP1p d hd
    have e2 := hP1q d hd
    have hmemp : d / 2 ∈ (Finset.range np).image p ↔
        (∃ t < θ.1, p t = d / 2) ∨ (∃ j < np - θ.1, p (θ.1 + j) = d / 2) := by
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, he⟩
        rcases Nat.lt_or_ge i θ.1 with h | h
        · exact Or.inl ⟨i, h, he⟩
        · exact Or.inr ⟨i - θ.1, by omega, by rw [show θ.1 + (i - θ.1) = i by omega]; exact he⟩
      · rintro (⟨t, ht, he⟩ | ⟨j, hj, he⟩)
        · exact ⟨t, by omega, he⟩
        · exact ⟨θ.1 + j, by omega, he⟩
    have hmemq : d / 2 ∈ (Finset.range nq).image q ↔
        (∃ t < θ.2, q t = d / 2) ∨ (∃ j < np - θ.1, p (θ.1 + j) = d / 2) := by
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, he⟩
        rcases Nat.lt_or_ge i θ.2 with h | h
        · exact Or.inl ⟨i, h, he⟩
        · exact Or.inr ⟨i - θ.2, by omega, by
            rw [hpq, show θ.2 + (i - θ.2) = i by omega]; exact he⟩
      · rintro (⟨t, ht, he⟩ | ⟨j, hj, he⟩)
        · exact ⟨t, by omega, he⟩
        · exact ⟨θ.2 + j, by omega, by rw [← hpq]; exact he⟩
    have key := zmod2_ind_cancel (A1 := ∃ t < θ.1, p t = d / 2) (A2 := ∃ t < θ.2, q t = d / 2)
      (T := ∃ j < np - θ.1, p (θ.1 + j) = d / 2)
      (by
        rintro ⟨⟨t, ht, he⟩, ⟨j, -, he'⟩⟩
        have := isInfGeodesic_injective hp (he.trans he'.symm); omega)
      (by
        rintro ⟨⟨t, ht, he⟩, ⟨j, -, he'⟩⟩
        exact hd2 _ t ht (he'.trans he.symm))
      (by
        rintro ⟨⟨t, ht, he⟩, ⟨t', ht', he'⟩⟩
        exact hd1 t t' ht (he.trans he'.symm))
    rw [if_congr hmemp rfl rfl] at e1
    rw [if_congr hmemq rfl rfl] at e2
    rw [← key]
    linear_combination e1 + e2 + (gp (2 * p 0) + gq (2 * q 0)) * h2
  · simp only [hP2p D D' hD hDD, hP2q D D' hD hDD]
  · have e1 := hc₁ gp colP _ d hs₁ hd
    have e2 := hc₂ gq colQ _ d hs₂ hd
    change gp d + gq d + gp (2 * p 0) + gq (2 * q 0) = 1
    rw [← e1, ← e2, (hcolp s₁ (by have := le_max_left s₁ (θ.1 + m); omega)).2,
      (hcolq s₂ (by have := le_max_left s₂ (θ.2 + m); omega)).1]
    linear_combination (gp (2 * p 0) + gq (2 * q 0)) * h2
  · have a1 := hcolp (θ.1 + j) (by have := le_max_right s₁ (θ.1 + m); omega)
    have a2 := hcolq (θ.2 + j) (by have := le_max_right s₂ (θ.2 + m); omega)
    rw [← hpq] at a2
    constructor
    · change gp (2 * p (θ.1 + j)) + gq (2 * p (θ.1 + j)) + gp (2 * p 0) + gq (2 * q 0) = 0
      rw [a1.1, a2.1]
      linear_combination (gp (2 * p 0) + gq (2 * q 0)) * h2
    · change gp (2 * p (θ.1 + j) + 1) + gq (2 * p (θ.1 + j) + 1) + gp (2 * p 0) + gq (2 * q 0) = 0
      rw [a1.2, a2.2]
      linear_combination (gp (2 * p 0) + gq (2 * q 0) + 1) * h2

/-- The segments before the coalescence share no edge with the other geodesic (from `ae_qgeod_merge` and the
minimality of `θ`). -/
theorem ae_segments_edge_disjoint (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      (∀ s t, s < θ.1 → p s ≠ q t) ∧ (∀ s t, t < θ.2 → p s ≠ q t) := by
  filter_upwards [ae_qgeod_merge W X left] with ξ hm k p q θ hp hq hθ
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  obtain ⟨-, hmin⟩ := coalescence_spec hθ
  have merge : ∀ s t, p s = q t → θ.1 ≤ s ∧ θ.2 ≤ t := by
    intro s t h
    obtain ⟨u, -, hu, -, -⟩ := hpq.1.2.2 s s le_rfl
    have h2 := hm (k - 1) k x x' p q hx hx' hpq hqq s t u hu (h ▸ hu)
    exact hmin (s, t) (fun r => by simpa [Nat.add_comm] using h2 r)
  exact ⟨fun s t hs h => by have := merge s t h; omega, fun s t ht h => by have := merge s t h; omega⟩

/-- **Separation of the slice region from the common tail, almost surely**, for the q-most geodesics from
`x_{k-1}` and `x_k`. -/
theorem ae_slice_stage_separation (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      ∀ f ∈ RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q),
      ∀ m : ℕ, ∀ᶠ K in atTop, ∃ h : ℕ → ZMod 2,
        (∀ d < 2 * (stageN (shiftSeq ξ 0) K).E.length, h d + h (d ^^^ 1) =
          if (∃ t < θ.1, p t = d / 2) ∨ (∃ t < θ.2, q t = d / 2) then 1 else 0) ∧
        (∀ D D' : Fin (2 * (stageN (shiftSeq ξ 0) K).E.length),
          D.1 ∉ (stageN (shiftSeq ξ 0) K).outerCycle →
          (phiOf (good_stageN (shiftSeq ξ 0) K)).SameCycle D D' → h D.1 = h D'.1) ∧
        (∀ d, faceIdOfDart (stageN (shiftSeq ξ 0) K) d = some f → h d = 1) ∧
        ∀ j ≤ m, h (2 * p (θ.1 + j)) = 0 ∧ h (2 * p (θ.1 + j) + 1) = 0 := by
  filter_upwards [Internal.LocalLimit.Exhaust.ae_oscZ W, ae_segments_edge_disjoint W X left]
    with ξ hO hdis k p q θ hp hq hθ f hf m
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  obtain ⟨hd1, hd2⟩ := hdis k p q θ hp hq hθ
  exact slice_stage_separation (hR_of_oscZ hO) hx hx' hpq.1 hqq.1 (coalescence_spec hθ).1 hd1 hd2 hf m

end BipolarBusemann.Internal.Section4

end
