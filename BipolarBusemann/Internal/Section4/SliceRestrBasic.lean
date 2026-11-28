module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRegionFinMain
public import BipolarBusemann.Internal.Section4.GeoMeasRegionRightIn
public import BipolarBusemann.Internal.Section4.Lemma43WestMain
public import BipolarBusemann.Internal.Transport.MirrorVtx

/-!
# Slice structure (packet SS): clauses (a) and (b) of `SliceRestrData`

* `theta_fst_pos_west`: for `k ≤ 0` the first coalescence number `θ_k^-` is positive.  Otherwise the geodesic from
  `x_k` passes through `x_{k-1} = λ_T^-`, `T = T_{1-k}`; an edge entering the tail of `λ_T` is older than `λ_T`
  (`glue_head_tail_lt`, through the half-plane/plane dictionary), but `x_{k-1}` is not a vertex of any stage
  before `T` (`xk_neg_first`).
* `ae_root_mem_sliceDSet`: `1 ≤ θ.1` and `p 0 ∈ sliceDSet` for all `k ∈ ℤ` (with `theta_fst_pos_east`).
* `flag_stable`, `flags_stable_of_finite`: the missing flags of a finite set of edges are constant after some
  stage (a present edge stays present).
* `ae_sliceRestr_stage`: the edge set of the slice is finite (`ae_slice_region_finite`), contains the root edge,
  and lies in a stage after which its flags are constant.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- **The root edge, `k ≤ 0`.**  The geodesic from `x_{-i}` does not pass through `x_{-(i+1)}`: an edge entering
`x_{-(i+1)} = λ_T^-` (`T = T_{i+1}`) is older than `λ_T` (`glue_head_tail_lt`), but `x_{-(i+1)}` is not a vertex
of any stage before `T` (`xk_neg_first`).  Hence the first coalescence number is positive. -/
theorem theta_fst_pos_west {X : XDPKind} {ξ : ℤ → Step} (hreg : PlaneReg ξ) (i : ℕ)
    {x x' : ℕ} {p q : ℕ → ℕ} (hx : xk (shiftSeq ξ 0) (-(i : ℤ) - 1) = some x)
    (hx' : xk (shiftSeq ξ 0) (-(i : ℤ)) = some x')
    (hp : IsInfGeodesic X (shiftSeq ξ 0) x p) (hq : IsInfGeodesic X (shiftSeq ξ 0) x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) : 1 ≤ θ.1 := by
  have hL := hL_of_oscZ hreg.osc
  by_contra h0
  have h1 : θ.1 = 0 := by omega
  have hxi : xk (shiftSeq ξ 0) (-(((i + 1 : ℕ)) : ℤ)) = some x := by
    rw [← hx]; congr 1; push_cast; ring
  rw [xk_neg hL] at hxi hx'
  have ex : x = endId (shiftSeq ξ 0) (Tk (shiftSeq ξ 0) (i + 1)) false := (Option.some.inj hxi).symm
  have ex' : x' = endId (shiftSeq ξ 0) (Tk (shiftSeq ξ 0) i) false := (Option.some.inj hx').symm
  have hmono := Tk_strictMono hL (show i < i + 1 by omega)
  have hpq : p 0 = q θ.2 := by simpa [h1] using hθ 0
  have htail : edgeEnd (shiftSeq ξ 0) (q θ.2) false = some x := by rw [← hpq]; exact hp.1
  rcases Nat.eq_zero_or_pos θ.2 with h2 | h2
  · rw [h2, hq.1] at htail
    have hxx : x' = x := Option.some.inj htail
    have hlt := endId_lt_nv (shiftSeq ξ 0) (Tk (shiftSeq ξ 0) i)
    rw [← ex', hxx, ex] at hlt
    have := (xk_neg_first hL (i + 1) (Tk (shiftSeq ξ 0) i)).mp hlt
    omega
  · obtain ⟨m, hm⟩ : ∃ m, θ.2 = m + 1 := ⟨θ.2 - 1, by omega⟩
    rw [hm, ← (hq.2.1 m).2] at htail
    obtain ⟨j, hj⟩ := (hq.2.1 m).1
    have hend := edgeEnd_lamId (shiftSeq ξ 0) j true
    rw [hj, htail] at hend
    have hjx : endId (shiftSeq ξ 0) j true = x := (Option.some.inj hend).symm
    -- the plane: the edge `λ_j` enters the tail of `λ_T`
    have hquot := (quot_eq_iff_endId ξ 0 j (Tk (shiftSeq ξ 0) (i + 1)) true false).mpr (hjx.trans ex)
    have hglue := (BipolarBusemann.MirrorPlaneIso.quot_eq_iff_glue ξ _ _).mp hquot
    have hlt := glue_head_tail_lt hreg hglue
    have hjT : j < Tk (shiftSeq ξ 0) (i + 1) := by omega
    -- but the head of `λ_j` is a vertex of the stage `j`
    have hnv : endId (shiftSeq ξ 0) j true < (stageN (shiftSeq ξ 0) j).nv := by
      have := ((good_stageN (shiftSeq ξ 0) j).inv.wf.edge_lt (lamId_lt (shiftSeq ξ 0) j)).2
      simpa [endId, lamId] using this
    rw [hjx, ex] at hnv
    have := (xk_neg_first hL (i + 1) j).mp hnv
    omega

/-- **The first coalescence number is positive, and the root edge is an edge of the slice**, for all `k ∈ ℤ`
(clause (b) of `SliceRestrData`). -/
theorem ae_root_mem_sliceDSet (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → 1 ≤ θ.1 ∧ ∀ R : Set ℕ, p 0 ∈ sliceDSet (shiftSeq ξ 0) p q θ R := by
  filter_upwards [ae_planeReg W] with ξ hreg k p q θ hp hq hθ
  have hR := hR_of_oscZ hreg.osc
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  have hpos : 1 ≤ θ.1 := by
    rcases lt_or_ge 0 k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      rw [show (j : ℤ) + 1 - 1 = (j : ℤ) by omega] at hx
      exact theta_fst_pos_east hR hx hx' hpq.1 hqq.1 (coalescence_spec hθ).1
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = -(i : ℤ) := ⟨(-k).toNat, by omega⟩
      exact theta_fst_pos_west hreg i hx hx' hpq.1 hqq.1 (coalescence_spec hθ).1
  exact ⟨hpos, fun R => Or.inl (Or.inl ⟨0, by omega, rfl⟩)⟩

/-! ### Clause (a) of `SliceRestrData`: a stage containing the slice, with stable flags -/

theorem flag_eq_of_lt {s : KState} {e : ℕ} (h : e < s.E.length) :
    (s.E[e]?.map ERec.missing) = some (s.edge e).missing := by
  simp [List.getElem?_eq_getElem h, edge_of_lt s h]

/-- The missing flag of an edge is eventually constant. -/
theorem flag_stable (ζ : ℕ → Step) {e K : ℕ} (hK : e < (stageN ζ K).E.length) :
    ∃ k₀, e < (stageN ζ k₀).E.length ∧ ∀ k, k₀ ≤ k →
      ((stageN ζ k).E[e]?.map ERec.missing) = ((stageN ζ k₀).E[e]?.map ERec.missing) := by
  by_cases h : ∃ K', K ≤ K' ∧ ((stageN ζ K').edge e).missing = false
  · obtain ⟨K', hKK, hm⟩ := h
    have hlt : e < (stageN ζ K').E.length := lt_of_lt_of_le hK (stageN_E_mono ζ hKK)
    refine ⟨K', hlt, fun k hk => ?_⟩
    rw [flag_eq_of_lt (lt_of_lt_of_le hlt (stageN_E_mono ζ hk)), flag_eq_of_lt hlt, hm,
      stage_present_persist ζ hk hlt hm]
  · refine ⟨K, hK, fun k hk => ?_⟩
    have h1 : ((stageN ζ k).edge e).missing = true := by
      by_contra hh
      exact h ⟨k, hk, by simpa using hh⟩
    have h2 : ((stageN ζ K).edge e).missing = true := by
      by_contra hh
      exact h ⟨K, le_rfl, by simpa using hh⟩
    rw [flag_eq_of_lt (lt_of_lt_of_le hK (stageN_E_mono ζ hk)), flag_eq_of_lt hK, h1, h2]

/-- A finite set of existing edges lies in one stage after which all its flags are constant. -/
theorem flags_stable_of_finite (ζ : ℕ → Step) {D : Set ℕ} (hfin : D.Finite)
    (hex : ∀ e ∈ D, ∃ K, e < (stageN ζ K).E.length) :
    ∃ k₀, (∀ e ∈ D, e < (stageN ζ k₀).E.length) ∧ ∀ k, k₀ ≤ k → ∀ e ∈ D,
      ((stageN ζ k).E[e]?.map ERec.missing) = ((stageN ζ k₀).E[e]?.map ERec.missing) := by
  classical
  have hst : ∀ e ∈ D, ∃ k₀, e < (stageN ζ k₀).E.length ∧ ∀ k, k₀ ≤ k →
      ((stageN ζ k).E[e]?.map ERec.missing) = ((stageN ζ k₀).E[e]?.map ERec.missing) := by
    intro e he
    obtain ⟨K, hK⟩ := hex e he
    exact flag_stable ζ hK
  choose! ke hke using hst
  refine ⟨hfin.toFinset.sup ke, fun e he => ?_, fun k hk e he => ?_⟩
  · exact lt_of_lt_of_le (hke e he).1
      (stageN_E_mono ζ (Finset.le_sup (f := ke) (hfin.mem_toFinset.mpr he)))
  · have hle : ke e ≤ hfin.toFinset.sup ke := Finset.le_sup (f := ke) (hfin.mem_toFinset.mpr he)
    rw [(hke e he).2 k (by omega), (hke e he).2 _ hle]

/-- **Clauses (a) and (b) of `SliceRestrData`, almost surely**: a stage containing the edge set of the slice
after which its flags are constant, and the root edge. -/
theorem ae_sliceRestr_stage (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      (sliceDSet (shiftSeq ξ 0) p q θ
        (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q))).Finite ∧
      p 0 ∈ sliceDSet (shiftSeq ξ 0) p q θ
        (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) ∧
      ∃ k₀, (∀ e ∈ sliceDSet (shiftSeq ξ 0) p q θ
          (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)),
          e < (stageN (shiftSeq ξ 0) k₀).E.length) ∧
        ∀ k', k₀ ≤ k' → ∀ e ∈ sliceDSet (shiftSeq ξ 0) p q θ
          (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)),
          ((stageN (shiftSeq ξ 0) k').E[e]?.map ERec.missing) =
            ((stageN (shiftSeq ξ 0) k₀).E[e]?.map ERec.missing) := by
  filter_upwards [ae_slice_region_finite W X left, ae_root_mem_sliceDSet W X left]
    with ξ hfin hroot k p q θ hp hq hθ
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  have hD := sliceDSet_finite (ζ := shiftSeq ξ 0) (p := p) (q := q) (θ := θ) (hfin k p q hp hq)
  refine ⟨hD, (hroot k p q θ hp hq hθ).2 _, flags_stable_of_finite _ hD ?_⟩
  rintro e ((⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨f, -, hf | hf⟩)
  · obtain ⟨n, hn, -⟩ := (isActiveEdge_iff _ _).mp (hpq.1.2.1 t).1
    exact ⟨n, hn⟩
  · obtain ⟨n, hn, -⟩ := (isActiveEdge_iff _ _).mp (hqq.1.2.1 t).1
    exact ⟨n, hn⟩
  · exact bdLeak_edge_lt hf
  · exact bdLeak_edge_lt hf

end BipolarBusemann.Internal.Section4

end
