module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceClassCond
public import BipolarBusemann.Internal.Section4.Thm17iLengths
public import BipolarBusemann.Internal.Section4.Thm17Edge
public import BipolarBusemann.Internal.Section4.Lemma43Final
public import BipolarBusemann.Internal.Section4.Lemma413Side
public import BipolarBusemann.Internal.Section4.Thm17Quad

/-!
# Slice structure (packet SS), the elementary facts: S0, V1, O1

* `faceSide_edges_finite` (**S0**): a face of `M_{0,∞}` has finitely many boundary edges (they are the edges of
  the face recorded by one face step); `sliceDSet_finite`: the edge set of a slice with a finite region is finite.
* `ae_segments_vertex_disjoint` (**V1**): the segments of `P_{x_{k-1}}`, `P_{x_k}` before the coalescence share no
  vertex except the coalescence vertex (`ae_qgeod_merge` and the minimality of `θ`).
* `sliceBdy_edge`, `ae_boundary_edge` (**O1**): for `k ≥ 1` the edge `λ_{η_{k-1}}` goes from `x_{k-1}` to `x_k` and
  has the external face of `M_{0,∞}` on its right (it is created by an east step, and an edge with a face on its
  right is created by the face step of that face).
* `theta_fst_pos_east`, `ae_root_mem_sliceDSet_east`: for `k ≥ 1` the first coalescence number `θ_k^-` is positive
  (acyclicity with the boundary edge), so the root edge `p 0` is an edge of the slice.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant

/-- **S0, finiteness.** A face of `M_{0,∞}` has finitely many boundary edges. -/
theorem faceSide_edges_finite (ζ : ℕ → Step) (f : ℕ) :
    {e | faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}.Finite := by
  by_cases hne : ∃ e s, faceSideHalf ζ e s = some f
  · obtain ⟨e₀, s₀, h₀⟩ := hne
    obtain ⟨t, x, y, hz, hF, -⟩ := faceSide_origin ζ h₀
    have key : ∀ e s, faceSideHalf ζ e s = some f →
        e ∈ (newFace (stageN ζ t) x y).1 ++ (newFace (stageN ζ t) x y).2 := by
      intro e s h
      obtain ⟨t', x', y', hz', hF', hmem⟩ := faceSide_origin ζ h
      have htt : t' = t := by
        have := lamId_inj ζ (hF'.symm.trans hF); omega
      subst htt
      rw [hz] at hz'
      obtain ⟨rfl, rfl⟩ := Step.face.inj hz'
      cases s
      · simp only [Bool.false_eq_true, ite_false] at hmem
        exact List.mem_append_left _ hmem
      · simp only [ite_true] at hmem
        exact List.mem_append_right _ hmem
    refine Set.Finite.subset (List.finite_toSet
      ((newFace (stageN ζ t) x y).1 ++ (newFace (stageN ζ t) x y).2)) ?_
    rintro e (h | h)
    · exact key e _ h
    · exact key e _ h
  · have : {e | faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (h | h)
      · exact hne ⟨e, _, h⟩
      · exact hne ⟨e, _, h⟩
    rw [this]; exact Set.finite_empty

/-- The edge set of a slice with a finite region is finite. -/
theorem sliceDSet_finite {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {R : Set ℕ} (hR : R.Finite) :
    (sliceDSet ζ p q θ R).Finite := by
  unfold sliceDSet
  refine Set.Finite.union (Set.Finite.union ?_ ?_) ?_
  · exact (Set.finite_lt_nat θ.1).image p |>.subset (by rintro e ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩)
  · exact (Set.finite_lt_nat θ.2).image q |>.subset (by rintro e ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩)
  · have : {e | ∃ f ∈ R, faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f} =
        ⋃ f ∈ R, {e | faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f} := by
      ext e; simp
    rw [this]
    exact hR.biUnion fun f _ => faceSide_edges_finite ζ f

/-- **V1.** The segments before the coalescence share no vertex except the coalescence vertex. -/
theorem ae_segments_vertex_disjoint (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      (∀ s t, s < θ.1 → t < θ.2 → edgeEnd (shiftSeq ξ 0) (p s) false ≠ edgeEnd (shiftSeq ξ 0) (q t) false) ∧
      (∀ s t, s < θ.1 → t < θ.2 → edgeEnd (shiftSeq ξ 0) (p s) true = edgeEnd (shiftSeq ξ 0) (q t) true →
        s + 1 = θ.1 ∧ t + 1 = θ.2) := by
  filter_upwards [ae_qgeod_merge W X left] with ξ hm k p q θ hp hq hθ
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  obtain ⟨-, hmin⟩ := coalescence_spec hθ
  have merge : ∀ s t, edgeEnd (shiftSeq ξ 0) (p s) false = edgeEnd (shiftSeq ξ 0) (q t) false →
      θ.1 ≤ s ∧ θ.2 ≤ t := by
    intro s t h
    obtain ⟨u, -, hu, -, -⟩ := hpq.1.2.2 s s le_rfl
    have h2 := hm (k - 1) k x x' p q hx hx' hpq hqq s t u hu (h ▸ hu)
    exact hmin (s, t) (fun r => by simpa [Nat.add_comm] using h2 r)
  refine ⟨fun s t hs ht h => ?_, fun s t hs ht h => ?_⟩
  · have := merge s t h; omega
  · have := merge (s + 1) (t + 1) (by rw [← (hpq.1.2.1 s).2, ← (hqq.1.2.1 t).2]; exact h)
    omega

/-- The boundary edge `λ_{η_j}` is created at the stage `η_j` (not by a face step). -/
theorem sliceBdy_cr {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (j : ℕ) :
    Cr ζ (eta ζ j) (lamId ζ (eta ζ j)) ∧ (eta ζ j = 0 ∨ ∃ n, eta ζ j = n + 1 ∧ ζ n = Step.east) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [eta_zero]
    exact ⟨⟨lamId_lt ζ 0, Or.inl rfl⟩, Or.inl rfl⟩
  · obtain ⟨n, hn, -, hLR, -⟩ := eta_new hR hj
    rcases LR_step_cases ζ n with h | ⟨-, hz, hUR, -⟩
    · exfalso
      rw [h] at hLR
      have := congrArg List.length hLR
      simp at this
    · have hlam : lamId ζ (n + 1) = (stageN ζ n).E.length := by
        rw [KState.lamId_succ, hz]; exact KState.active_stepEast_nil hUR
      rw [hn]
      refine ⟨⟨lamId_lt ζ (n + 1), Or.inr ?_⟩, Or.inr ⟨n, rfl, hz⟩⟩
      simp [hlam]

/-- **O1, deterministic form.**  The edge `λ_{η_j}` goes from `x_j` to `x_{j+1}` and has the external face on
its right. -/
theorem sliceBdy_edge {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (j : ℕ) :
    IsActiveEdge ζ (lamId ζ (eta ζ j)) ∧
      edgeEnd ζ (lamId ζ (eta ζ j)) false = xk ζ (j : ℤ) ∧
      edgeEnd ζ (lamId ζ (eta ζ j)) true = xk ζ ((j : ℤ) + 1) ∧
      faceSideHalf ζ (lamId ζ (eta ζ j)) true = none := by
  obtain ⟨h1, h2, h3⟩ := t17_edge hR j
  refine ⟨h1, by rw [h2, t17_xk_nat hR j], ?_, ?_⟩
  · rw [h3]
    have := t17_xk_nat hR (j + 1)
    rw [Nat.cast_add, Nat.cast_one] at this
    exact this.symm
  · cases h : faceSideHalf ζ (lamId ζ (eta ζ j)) true with
    | none => rfl
    | some f =>
      exfalso
      obtain ⟨t, x, y, hz, -, hr⟩ := faceSide_origin ζ h
      simp only [ite_true] at hr
      obtain ⟨hcr, -⟩ := newFace_cr hz hr
      obtain ⟨hcr', h0 | ⟨n, hn, hzn⟩⟩ := sliceBdy_cr hR j
      · have := cr_unique hcr hcr'; omega
      · have := cr_unique hcr hcr'
        have : t = n := by omega
        subst this
        rw [hz] at hzn
        exact Step.noConfusion hzn

/-- **O1.**  The boundary edge for `k ≥ 1`: `x_{k-1} → x_k` with the external face of `M_{0,∞}` on its right. -/
theorem ae_boundary_edge (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ), 1 ≤ k → ∃ b : ℕ, IsActiveEdge (shiftSeq ξ 0) b ∧
      edgeEnd (shiftSeq ξ 0) b false = xk (shiftSeq ξ 0) (k - 1) ∧ edgeEnd (shiftSeq ξ 0) b true = xk (shiftSeq ξ 0) k ∧
      faceSideHalf (shiftSeq ξ 0) b true = none := by
  filter_upwards [Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ hO k hk
  have hR := hR_of_oscZ hO
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := sliceBdy_edge hR j
  exact ⟨_, h1, by simpa using h2, h3, h4⟩

/-- **The root edge, `k ≥ 1`.**  For `k = j + 1 ≥ 1` the first coalescence number is positive: otherwise the
geodesic from `x_{j+1}` would pass through `x_j`, and with the boundary edge `x_j → x_{j+1}` this is a directed
cycle of `M_{0,∞}`. -/
theorem theta_fst_pos_east {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {j : ℕ}
    {x x' : ℕ} {p q : ℕ → ℕ} (hx : xk ζ (j : ℤ) = some x) (hx' : xk ζ ((j : ℤ) + 1) = some x')
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) : 1 ≤ θ.1 := by
  by_contra h0
  have h1 : θ.1 = 0 := by omega
  obtain ⟨ha, ht, hh, -⟩ := sliceBdy_edge hR j
  rw [hx] at ht
  rw [hx'] at hh
  let e : hpOf ζ x ⟶ hpOf ζ x' := ⟨lamId ζ (eta ζ j), ha, ht, hh⟩
  have hpq : p 0 = q θ.2 := by simpa [h1] using hθ 0
  have htail : edgeEnd ζ (q θ.2) false = some x := by rw [← hpq]; exact hp.1
  rcases Nat.eq_zero_or_pos θ.2 with h2 | h2
  · rw [h2, hq.1] at htail
    have hxx : x' = x := Option.some.inj htail
    subst hxx
    exact t17_no_cycle (x := hpOf ζ x') (y := hpOf ζ x') rfl Quiver.Path.nil e Quiver.Path.nil
  · obtain ⟨m, hm⟩ : ∃ m, θ.2 = m + 1 := ⟨θ.2 - 1, by omega⟩
    rw [hm, ← (hq.2.1 m).2] at htail
    obtain ⟨r⟩ := reach_of_isInfGeodesic hq m htail
    exact t17_no_cycle (x := hpOf ζ x) (y := hpOf ζ x) rfl Quiver.Path.nil e r

/-- Almost surely, for `k ≥ 1` the root edge `p 0` of the slice `G_k` is an edge of the first segment, hence an
edge of the slice (clause (b) of `SliceRestrData` for `k ≥ 1`). -/
theorem ae_root_mem_sliceDSet_east (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ), 1 ≤ k →
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → 1 ≤ θ.1 ∧ ∀ R : Set ℕ, p 0 ∈ sliceDSet (shiftSeq ξ 0) p q θ R := by
  filter_upwards [Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ hO k p q θ hk hp hq hθ
  have hR := hR_of_oscZ hO
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  rw [show (j : ℤ) + 1 - 1 = (j : ℤ) by omega] at hx
  have hpos := theta_fst_pos_east hR hx hx' hpq.1 hqq.1 (coalescence_spec hθ).1
  exact ⟨hpos, fun R => Or.inl (Or.inl ⟨0, by omega, rfl⟩)⟩

end BipolarBusemann.Internal.Section4

end
