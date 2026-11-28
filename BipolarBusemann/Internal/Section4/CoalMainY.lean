module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CoalMainX
public import BipolarBusemann.Internal.Section4.Prop18YVtx
public import BipolarBusemann.Frozen.Quadrant.qGeodY

/-!
# Coalescence of q-most geodesics (packet B8a-2), part 3: the vertices `y_k`

All `y_k`, `k ≥ 0`, are vertices of `M̂_{0,∞}` (`hatVtx_yVtx`), reachable from `x_0` along the leftmost path
`β_0^V`.  The cut vertices `hatCutVtx ξ 0 j` of `M̂_{0,∞}` (`path_visits_hatCut`) play the role of the common
cut vertices of `ae_infGeodesic_visits_cut`, so two q-most geodesics from `y_k`, `y_{k'}` merge, using the
suffix property and uniqueness at `n = 0`.

* `ae_qmost_suffix_zero`: the suffix property of `M_{0,∞}` at `n = 0`;
* `ae_qgeodY_coalesce`, `ae_qGeodY_isSome`, `ae_thetaY_spec`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver MeasureTheory BipolarBusemann.Internal.Quadrant

/-- A leftmost path of `M_{0,∞}` is a path of the quiver. -/
theorem leftVtxHalf_path (ζ : ℕ → Step) :
    ∀ (k : ℕ) {v w : ℕ}, leftVtxHalf ζ v k = some w →
      Nonempty (Quiver.Path (hpOf ζ v) (hpOf ζ w)) := by
  intro k
  induction k with
  | zero =>
    intro v w h
    have : v = w := Option.some.inj h
    subst this
    exact ⟨Quiver.Path.nil⟩
  | succ k ih =>
    intro v w h
    simp only [leftVtxHalf] at h
    obtain ⟨u, hu, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h''⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨hact, htail⟩ := leftOutHalf_spec ζ he
    obtain ⟨r⟩ := ih hu
    exact ⟨r.cons (⟨e, hact, htail, h''⟩ : hpOf ζ u ⟶ hpOf ζ w)⟩

/-- Some head of an infinite geodesic lies outside any given finite set. -/
theorem exists_head_not_mem {ζ : ℕ → Step} {X : XDPKind} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) {S : Set (HalfPlane ζ)} (hS : S.Finite) :
    ∃ i v, edgeEnd ζ (p i) true = some v ∧ hpOf ζ v ∉ S := by
  obtain ⟨t, t0, ht, hth, -⟩ := path_along hp
  have hinj : Function.Injective (fun i : ℕ => hpOf ζ (t (i + 1))) := by
    intro i j h
    have h' : t (i + 1) = t (j + 1) := h
    exact isInfGeodesic_head_injective hp (hth i) (h' ▸ hth j)
  by_contra hall
  push Not at hall
  exact (Set.infinite_range_of_injective hinj)
    (hS.subset (by rintro _ ⟨i, rfl⟩; exact hall i _ (hth i)))

/-- **Visiting the cut vertices of `M̂_{n,∞}`.**  An infinite geodesic from a vertex `y` reachable from `x_l`
has an edge ending at the `j`-th cut vertex of `M̂_{n,∞}` for all large `j`. -/
theorem visits_hatCut_of_geod {ξ : ℤ → Step} {n : ℕ} (c : HatCtx ξ n) {y : ℕ}
    (hy : Nonempty (Quiver.Path (hatSrc ξ n) (hpOf (shiftSeq ξ 0) y))) {X : XDPKind} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X (shiftSeq ξ 0) y p) :
    ∃ J : ℕ, ∀ j, J ≤ j → ∃ i, edgeEnd (shiftSeq ξ 0) (p i) true = some (hpNat (hatCutVtx ξ n j)) := by
  obtain R := hy.some
  have hbad : {j : ℕ | hatCutVtx ξ n j ∈ R.vertices}.Finite :=
    (List.finite_toSet R.vertices).preimage (hatCutVtx_injective c).injOn
  obtain ⟨B, hB⟩ := hbad.bddAbove
  refine ⟨B + 1, fun j hj => ?_⟩
  have hjR : hatCutVtx ξ n j ∉ R.vertices := fun h => by have := hB h; omega
  obtain ⟨t, t0, ht, hth, hpath⟩ := path_along hp
  obtain ⟨i, v, hv, hvS⟩ := exists_head_not_mem hp (hatBeadSet_finite ξ n j)
  have hvt : v = t (i + 1) := Option.some.inj (hv.symm.trans (hth i))
  subst hvt
  obtain ⟨r, hr⟩ := hpath (i + 1)
  have hvis := path_visits_hatCut c j hvS (R.comp r)
  rw [Quiver.Path.vertices_comp] at hvis
  rcases List.mem_append.mp hvis with h | h
  · exact absurd (List.mem_of_mem_dropLast h) hjR
  · obtain ⟨a, -, ha⟩ := hr _ h
    cases a with
    | zero =>
      exfalso
      apply hjR
      rw [ha, t0]
      exact R.end_mem_vertices
    | succ a => exact ⟨a, by rw [hth a]; exact congrArg some ha.symm⟩

/-- The suffix property at `n = 0`, almost surely. -/
theorem ae_qmost_suffix_zero (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (x : ℕ) (p : ℕ → ℕ), HatVtx ξ 0 x → IsQMostGeodesic left X (shiftSeq ξ 0) x p →
      ∀ (i y : ℕ), edgeEnd (shiftSeq ξ 0) (p i) false = some y →
        IsQMostGeodesic left X (shiftSeq ξ 0) y (fun t => p (i + t)) := by
  filter_upwards [cmpCtx_zero_ae W, ae_qmost_hat_zero W X left, ae_barrier_hat_eq_zero W,
    ae_beadGood_hat_zero W, ae_existsUnique_reach_zero W X left] with ξ hc hq hbar hbg hex
    x p hx hp i y hy
  have hbg' : BeadGood (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) := by rw [Nat.cast_zero]; exact hbg
  exact qmost_suffix_half_of_hat hc hbg' left X (fun a ha => hbar left a ha)
    (by simpa using hq) hx (hex x hx) hp i y hy

/-- **Coalescence from the vertices `y_k`.** -/
theorem ae_qgeodY_coalesce (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k k' y y' : ℕ) (p p' : ℕ → ℕ),
      yVtx (shiftSeq ξ 0) k = some y → yVtx (shiftSeq ξ 0) k' = some y' →
      IsQMostGeodesic left X (shiftSeq ξ 0) y p → IsQMostGeodesic left X (shiftSeq ξ 0) y' p' →
      ∃ a b : ℕ, ∀ t, p (t + a) = p' (t + b) := by
  filter_upwards [ae_y_vtx W, cmpCtx_zero_ae W, ae_qmost_suffix_zero W X left,
    ae_existsUnique_reach_zero W X left] with ξ hy hc hsuf hex k k' y y' p p' hk hk' hp hp'
  obtain ⟨hctx, -⟩ := hy
  have hroot : ∀ {k w : ℕ}, yVtx (shiftSeq ξ 0) k = some w →
      Nonempty (Quiver.Path (hatSrc ξ 0) (hpOf (shiftSeq ξ 0) w)) := fun hk =>
    leftVtxHalf_path (shiftSeq ξ 0) _ hk
  obtain ⟨J, hJ⟩ := visits_hatCut_of_geod hctx (hroot hk) hp.1
  obtain ⟨J', hJ'⟩ := visits_hatCut_of_geod hctx (hroot hk') hp'.1
  obtain ⟨i, hi⟩ := hJ (max J J') (le_max_left _ _)
  obtain ⟨j, hj⟩ := hJ' (max J J') (le_max_right _ _)
  have hi' : edgeEnd (shiftSeq ξ 0) (p (i + 1)) false = some (hpNat (hatCutVtx ξ 0 (max J J'))) := by
    rw [← (hp.1.2.1 i).2]; exact hi
  have hj' : edgeEnd (shiftSeq ξ 0) (p' (j + 1)) false = some (hpNat (hatCutVtx ξ 0 (max J J'))) := by
    rw [← (hp'.1.2.1 j).2]; exact hj
  have hyv := hatVtx_yVtx hc hk
  have hyv' := hatVtx_yVtx hc hk'
  have hv := hatVtx_of_isInfGeodesic hc hyv hp.1 (i + 1) hi'
  have h1 := hsuf y p hyv hp (i + 1) _ hi'
  have h2 := hsuf y' p' hyv' hp' (j + 1) _ hj'
  obtain ⟨u, -, hu⟩ := hex _ hv
  have := (hu _ h1).trans (hu _ h2).symm
  exact ⟨i + 1, j + 1, fun t => by
    have h := congrFun this t
    rwa [Nat.add_comm (i + 1) t, Nat.add_comm (j + 1) t] at h⟩

/-- `P^q_{y_k}` exists for every `k`, almost surely. -/
theorem ae_qGeodY_isSome (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, (qGeodY left X (shiftSeq ξ 0) k).isSome := by
  filter_upwards [ae_existsUnique_yk W X left, ae_y_vtx W] with ξ hex hy k
  obtain ⟨-, hv⟩ := hy
  obtain ⟨w, hw, -⟩ := hv k
  obtain ⟨p, hp, hu⟩ := hex k w hw
  unfold qGeodY
  rw [hw, Option.bind_some, qGeodFrom_eq_some hp hu]
  rfl

/-- **The coalescence numbers of the `y`-geodesics.** -/
theorem ae_thetaY_spec (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, 1 ≤ k → ∃ (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeodY left X (shiftSeq ξ 0) (k - 1) = some p ∧ qGeodY left X (shiftSeq ξ 0) k = some q ∧
      coalescence? p q = some θ := by
  filter_upwards [ae_existsUnique_yk W X left, ae_y_vtx W, ae_qgeodY_coalesce W X left] with ξ hex hy hco
    k hk
  obtain ⟨-, hv⟩ := hy
  obtain ⟨w, hw, -⟩ := hv (k - 1)
  obtain ⟨w', hw', -⟩ := hv k
  obtain ⟨p, hp, hup⟩ := hex (k - 1) w hw
  obtain ⟨q, hq, huq⟩ := hex k w' hw'
  obtain ⟨a, b, hab⟩ := hco (k - 1) k w w' p q hw hw' hp hq
  obtain ⟨θ, hθ⟩ := coalescence_isSome_of_injective (isInfGeodesic_injective hp.1)
    (isInfGeodesic_injective hq.1) ⟨a, b, hab⟩
  refine ⟨p, q, θ, ?_, ?_, hθ⟩
  · unfold qGeodY
    rw [hw, Option.bind_some, qGeodFrom_eq_some hp hup]
  · unfold qGeodY
    rw [hw', Option.bind_some, qGeodFrom_eq_some hq huq]

end BipolarBusemann.Internal.Section4

end
