module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceOuterRet
public import BipolarBusemann.Internal.Section4.SliceOuterEast

/-!
# Slice structure (packet SS), round 3: late stages carry `SliceLate`; `ae_sliceRestrData`, `ae_sliceG_isSome`

* `sliceLate_eventually`: for the two geodesics from `x_{k-1}`, `x_k`, every late stage satisfies `SliceLate`
  (this is the non-vacuity of `SliceLate` and `SliceFrame` for the real objects).
* `ae_sliceRestrData`: the four facts of `SliceRestrData`, almost surely (interface statement).
* `ae_sliceG_isSome`: almost surely all slices `G_k` exist (interface statement).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.CutGlue

/-- The edges of an infinite geodesic are present in all late stages. -/
theorem seg_present_stage {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ x q) (m : ℕ) :
    ∃ K, ∀ K', K ≤ K' → ∀ i ≤ m, ((stageN ζ K').edge (q i)).missing = false := by
  induction m with
  | zero =>
    obtain ⟨k', hk'⟩ := (hq.2.1 0).1
    refine ⟨k', fun K' hK' i hi => ?_⟩
    rw [Nat.le_zero.mp hi, ← hk']
    exact stage_present_persist ζ hK' (lamId_lt ζ k') (lamId_present ζ k')
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨k', hk'⟩ := (hq.2.1 (m + 1)).1
    refine ⟨max K k', fun K' hK' i hi => ?_⟩
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact hK K' (by omega) i (by omega)
    · rw [show i = m + 1 by omega, ← hk']
      exact stage_present_persist ζ (show k' ≤ K' by omega) (lamId_lt ζ k') (lamId_present ζ k')

/-- The recorded face ids of the boundary edges of a face, in all late stages. -/
theorem faceId_eventually_all {ζ : ℕ → Step} (f : ℕ) :
    ∃ T, ∀ K, T ≤ K → ∀ e σ, faceSideHalf ζ e σ = some f →
      faceIdOfDart (stageN ζ K) (2 * e + if σ then 1 else 0) = some f := by
  by_cases hex : ∃ e σ, faceSideHalf ζ e σ = some f
  · obtain ⟨e₀, σ₀, h₀⟩ := hex
    obtain ⟨t, x, y, hz, rfl, -⟩ := faceSide_origin ζ h₀
    refine ⟨t + 1, fun K hK e σ h => ?_⟩
    obtain ⟨t', x', y', hz', hF', hmem⟩ := faceSide_origin ζ h
    have htt : t' = t := by have := lamId_inj ζ hF'; omega
    subst htt
    rw [hz] at hz'
    obtain ⟨rfl, rfl⟩ := Step.face.inj hz'
    refine faceId_newFace_stage hz hK (mem_faceCycle.mpr ?_)
    cases σ
    · exact Or.inl ⟨e, by simpa using hmem, by simp⟩
    · exact Or.inr ⟨e, by simpa using hmem, by simp⟩
  · exact ⟨0, fun K _ e σ h => absurd ⟨e, σ, h⟩ hex⟩

/-- **Every late stage satisfies `SliceLate`.** -/
theorem sliceLate_eventually {X : XDPKind} {ξ : ℤ → Step} (hreg : PlaneReg ξ)
    (hG : ZlGoodSeq (shiftSeq ξ 0)) {k : ℤ} {x x' : ℕ} {p q : ℕ → ℕ}
    (hx : xk (shiftSeq ξ 0) (k - 1) = some x) (hx' : xk (shiftSeq ξ 0) k = some x')
    (hp : IsInfGeodesic X (shiftSeq ξ 0) x p) (hq : IsInfGeodesic X (shiftSeq ξ 0) x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1)
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t) (hd2 : ∀ s t, t < θ.2 → p s ≠ q t)
    (hV1 : ∀ s t, s < θ.1 → t < θ.2 →
      edgeEnd (shiftSeq ξ 0) (p s) false ≠ edgeEnd (shiftSeq ξ 0) (q t) false)
    (hDk : ∃ k₀, ∀ e ∈ sliceDSet (shiftSeq ξ 0) p q θ (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
      LeftFacesHalf (shiftSeq ξ 0) (Set.range q)), e < (stageN (shiftSeq ξ 0) k₀).E.length) :
    ∀ᶠ K in atTop, ∃ (B : List ℕ) (hc : ℕ → ZMod 2),
      SliceLate X (shiftSeq ξ 0) p q θ x x' K B hc ∧
      (0 < k → B = [2 * lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (k - 1).toNat) + 1]) ∧
      (k ≤ 0 → ∀ d ∈ B, ∃ e ∈ (stageN (shiftSeq ξ 0) K).LL, d = 2 * e + 1) := by
  have hR := hR_of_oscZ hreg.osc
  obtain ⟨hLz, hRz⟩ := hG
  have hfin := slice_region_finite hR hx hx' hp hq hθ hd1 hd2
  obtain ⟨Kp, hKp⟩ := sliceGeod_stage_prefix hp θ.1
  obtain ⟨Kq, hKq⟩ := sliceGeod_stage_prefix hq θ.2
  obtain ⟨Kpp, hKpp⟩ := seg_present_stage hp θ.1
  obtain ⟨Kqp, hKqp⟩ := seg_present_stage hq θ.2
  obtain ⟨k₀, hk₀⟩ := hDk
  have hHD : ∀ᶠ K in atTop, ∀ f ∈ RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
      LeftFacesHalf (shiftSeq ξ 0) (Set.range q), ∀ e σ, faceSideHalf (shiftSeq ξ 0) e σ = some f →
      faceIdOfDart (stageN (shiftSeq ξ 0) K) (2 * e + if σ then 1 else 0) = some f := by
    refine (Filter.eventually_all_finite hfin).2 (fun f _ => ?_)
    obtain ⟨T, hT⟩ := faceId_eventually_all (ζ := shiftSeq ξ 0) f
    filter_upwards [eventually_ge_atTop T] with K hK using hT K hK
  have hU : ∀ᶠ K in atTop, 0 < k → ∀ d ∈ (stageN (shiftSeq ξ 0) K).outerCycle,
      (stageN (shiftSeq ξ 0) K).vt d = x' →
      d = 2 * lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (k - 1).toNat) + 1 := by
    by_cases hk : 0 < k
    · have hx'' : xk (shiftSeq ξ 0) (((k - 1).toNat : ℤ) + 1) = some x' := by
        rw [show (((k - 1).toNat : ℤ) + 1) = k by omega]; exact hx'
      filter_upwards [east_outer_unique hLz hRz hR (k - 1).toNat hx''] with K hK _ using hK
    · exact Eventually.of_forall fun K hk' => absurd hk' hk
  filter_upwards [slice_frame hR hx hx' hp hq hθ hd1 hd2, hHD, hU,
    eventually_ge_atTop (max (max Kp Kq) (max (max Kpp Kqp) k₀))] with K hF hHDK hUK hKge
  obtain ⟨B, hc, F, hEast, hWest⟩ := hF
  have hBodd : ∀ d ∈ B, d % 2 = 1 := by
    intro d hd
    rcases lt_or_ge 0 k with hk | hk
    · rw [hEast hk] at hd
      rw [List.mem_singleton.mp hd]; omega
    · obtain ⟨e, -, rfl⟩ := hWest hk d hd; omega
  have hpK : ∀ i ≤ θ.1, p i < (stageN (shiftSeq ξ 0) K).E.length := fun i hi =>
    lt_of_lt_of_le (hKp i hi) (stageN_E_mono _ (by omega))
  have hqK : ∀ i ≤ θ.2, q i < (stageN (shiftSeq ξ 0) K).E.length := fun i hi =>
    lt_of_lt_of_le (hKq i hi) (stageN_E_mono _ (by omega))
  refine ⟨B, hc, ⟨hp, hq, hθ, hpos, hd1, hV1, hpK, hqK, F, ?_, ?_, hHDK,
    fun t ht => hKpp K (by omega) t (by omega), fun t ht => hKqp K (by omega) t (by omega),
    fun e he => lt_of_lt_of_le (hk₀ e he) (stageN_E_mono _ (by omega))⟩, hEast, hWest⟩
  · intro d hd hd'
    have h1 := hBodd d hd
    have h2 := hBodd _ hd'
    rcases Nat.even_or_odd' d with ⟨c, hc' | hc'⟩
    · omega
    · rw [hc', xor1_odd] at h2; omega
  · intro hθ2
    have hk : 0 < k := by
      by_contra hk
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = -(i : ℤ) := ⟨(-k).toNat, by omega⟩
      have := theta_snd_pos_west hreg i hx' hp hq hθ hpos
      omega
    refine slice_left_link hp hq hθ hpos hd1 hV1 hpK hqK F hBodd hθ2 (fun d hd hv => ?_)
    rw [hEast hk, hUK hk d hd hv]
    simp

/-- **Almost surely, every late stage satisfies `SliceLate`** for the q-most geodesics from `x_{k-1}`, `x_k`. -/
theorem ae_sliceLate (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∃ x x' : ℕ, ∀ᶠ K in atTop, ∃ (B : List ℕ) (hc : ℕ → ZMod 2),
        SliceLate X (shiftSeq ξ 0) p q θ x x' K B hc ∧
        (0 < k → B = [2 * lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (k - 1).toNat) + 1]) ∧
        (k ≤ 0 → ∀ d ∈ B, ∃ e ∈ (stageN (shiftSeq ξ 0) K).LL, d = 2 * e + 1) := by
  filter_upwards [ae_planeReg W, ae_goodSeq_all W, ae_segments_edge_disjoint W X left,
    ae_segments_vertex_disjoint W X left, ae_root_mem_sliceDSet W X left, ae_sliceRestr_stage W X left]
    with ξ hreg hG hdis hV hroot hst k p q θ hp hq hθ
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  obtain ⟨hd1, hd2⟩ := hdis k p q θ hp hq hθ
  obtain ⟨-, -, k₀, hk₀, -⟩ := hst k p q θ hp hq hθ
  exact ⟨x, x', sliceLate_eventually hreg (hG 0) hx hx' hpq.1 hqq.1 (coalescence_spec hθ).1
    (hroot k p q θ hp hq hθ).1 hd1 hd2 (hV k p q θ hp hq hθ).1 ⟨k₀, hk₀⟩⟩

/-- **`ae_sliceRestrData`** (B8b-rest): the four facts of `SliceRestrData`, almost surely. -/
theorem ae_sliceRestrData (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      SliceRestrData (shiftSeq ξ 0) p q θ
        (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) := by
  filter_upwards [ae_sliceLate W X left, ae_sliceRestr_stage W X left,
    ae_slice_restrict_connected W X left] with ξ hlate hst hconn k p q θ hp hq hθ
  obtain ⟨x, x', hev⟩ := hlate k p q θ hp hq hθ
  obtain ⟨-, hp0, k₀, -, hflag⟩ := hst k p q θ hp hq hθ
  obtain ⟨K, ⟨B, hc, L, -, -⟩, hK⟩ := (hev.and (eventually_ge_atTop k₀)).exists
  have h0 : 2 * p 0 < 2 * (stageN (shiftSeq ξ 0) K).E.length := by have := L.hD _ hp0; omega
  refine ⟨K, L.hD, fun k' hk' e he => ?_, hp0, L.missingOuter h0 _, hconn k p q θ hp hq hθ K L.hD⟩
  rw [hflag k' (by omega) e he, hflag K hK e he]

/-- **`ae_sliceG_isSome`.**  Almost surely all the slices `G^q_k`, `k ∈ ℤ`, exist. -/
theorem ae_sliceG_isSome (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left X (shiftSeq ξ 0) k).isSome :=
  ae_sliceG_isSome_of_restrData W X left (ae_sliceRestrData W X left)

end BipolarBusemann.Internal.Section4

end
