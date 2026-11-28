module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CoalHelpSuffix
public import BipolarBusemann.Internal.Section4.BdDictFinal2
public import BipolarBusemann.Internal.Section4.CommonCut

/-!
# Coalescence of q-most geodesics (packet B8a-2), part 1: the suffix property in `M_{0,∞}`

* `qmost_suffix_half_of_hat`: the suffix property transferred from `M(ẑ)` to `M_{0,∞}` for a start vertex
  of `M̂_{n,∞}` (deterministic, conditional on the barrier equalities and on uniqueness, which are
  hypotheses of this helper);
* `ae_qmost_suffix_half`: almost surely, at every `τ_k`, the suffix of a q-most geodesic from a vertex of
  `M̂_{τ_k,∞}` is the q-most geodesic from its starting vertex.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant

/-- The suffix property of `M_{0,∞}` from the suffix property of `M(ẑ)` (conditional helper: the barrier
equalities and the uniqueness at the start vertex are hypotheses). -/
theorem qmost_suffix_half_of_hat {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n)
    (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) (left : Bool) (X : XDPKind)
    (hB : ∀ a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))), HatReach ξ n a →
      barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
        hatEdgeId ξ n '' barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1)
    (hq : ∀ x : HalfPlane (Zhat (shiftSeq ξ (n : ℤ))),
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) x p)
    {x : ℕ} (hx : HatVtx ξ n x)
    (hu : ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) x p) {p : ℕ → ℕ}
    (hp : IsQMostGeodesic left X (shiftSeq ξ 0) x p) (i y : ℕ)
    (hy : edgeEnd (shiftSeq ξ 0) (p i) false = some y) :
    IsQMostGeodesic left X (shiftSeq ξ 0) y (fun t => p (i + t)) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨q0, hq0, -⟩ := hq a.1
  have hι := isQMost_hat_to_half_of_barrier hc left X a ha (hB a ha) q0 hq0
  obtain ⟨p1, -, hp1⟩ := hu
  have hpe : p = fun i => hatEdgeId ξ n (q0 i) := (hp1 p hp).trans (hp1 _ hι).symm
  subst hpe
  obtain ⟨k, hk, hr⟩ := path_idx hc ha hq0.1.1 hq0.1.2.1 i
  have hy' : edgeEnd (Zhat (shiftSeq ξ (n : ℤ))) (q0 i) false =
      some (usedEnd ξ n k false).1 := by
    rw [hk, edgeEnd_lamId]; rfl
  have hs := qmost_suffix_quad hg left X hq0 i hy'
  have hs' := isQMost_hat_to_half_of_barrier hc left X (usedEnd ξ n k false) hr
    (hB _ hr) _ hs
  have hye : y = (hatToHalf0 ξ n (usedEnd ξ n k false)).1 := by
    rw [hatToHalf0_endId hc (usedEnd ξ n k false) k false rfl]
    have h := hy
    simp only [hk, hatEdgeId_lam, edgeEnd_lamId] at h
    exact (Option.some.inj h).symm
  rw [hye]
  exact hs'

/-- **The suffix property in `M_{0,∞}`, almost surely.**  At every `τ_k`, the suffix of a q-most geodesic
from a vertex of `M̂_{τ_k,∞}` is the q-most geodesic from its start vertex. -/
theorem ae_qmost_suffix_half (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → ∀ (x : ℕ) (p : ℕ → ℕ),
      HatVtx ξ n x → IsQMostGeodesic left X (shiftSeq ξ 0) x p → ∀ (i y : ℕ),
        edgeEnd (shiftSeq ξ 0) (p i) false = some y →
          IsQMostGeodesic left X (shiftSeq ξ 0) y (fun t => p (i + t)) := by
  filter_upwards [cmpCtx_ae W, ae_qmost_hat_tau W X left, ae_barrier_hat_eq_tau W,
    ae_beadGood_hat_tau W, ae_existsUnique_reach W X left] with ξ hcmp hq hbar hbg hex
    k n hn x p hx hp i y hy
  exact qmost_suffix_half_of_hat (hcmp k n hn) (hbg k n hn) left X (fun a ha => hbar k n hn left a ha)
    (hq k n hn) hx (hex k n hn x hx) hp i y hy

/-- The start vertex and the heads of the edges of an infinite geodesic are vertices of `M̂_{n,∞}` once the
start vertex is. -/
theorem hatVtx_of_isInfGeodesic {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n) {X : XDPKind} {x : ℕ}
    {p : ℕ → ℕ} (hx : HatVtx ξ n x) (hp : IsInfGeodesic X (shiftSeq ξ 0) x p) (i : ℕ) {v : ℕ}
    (hv : edgeEnd (shiftSeq ξ 0) (p i) false = some v) : HatVtx ξ n v := by
  cases i with
  | zero =>
    have : x = v := Option.some.inj (hp.1.symm.trans hv)
    rwa [← this]
  | succ i =>
    have h1 : edgeEnd (shiftSeq ξ 0) (p i) true = some v := by rw [(hp.2.1 i).2]; exact hv
    obtain ⟨r⟩ := reach_of_isInfGeodesic hp i h1
    exact hatVtx_of_path hc hx r

/-- **Merging at a common vertex.**  Two q-most geodesics from boundary vertices `x_k`, `x_{k'}` that pass
through a common vertex `v` coincide from `v` on. -/
theorem ae_qgeod_merge (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k k' : ℤ) (x x' : ℕ) (p p' : ℕ → ℕ),
      xk (shiftSeq ξ 0) k = some x → xk (shiftSeq ξ 0) k' = some x' →
      IsQMostGeodesic left X (shiftSeq ξ 0) x p → IsQMostGeodesic left X (shiftSeq ξ 0) x' p' →
      ∀ (i j v : ℕ), edgeEnd (shiftSeq ξ 0) (p i) false = some v →
        edgeEnd (shiftSeq ξ 0) (p' j) false = some v → ∀ t, p (i + t) = p' (j + t) := by
  filter_upwards [ae_qmost_suffix_half W X left, ae_existsUnique_reach W X left, cmpCtx_ae W,
    ae_tauK_isSome W] with ξ hsuf hex hcmp htau k k' x x' p p' hx hx' hp hp' i j v hi hj t
  obtain ⟨n, hn⟩ := htau k
  obtain ⟨n', hn'⟩ := htau k'
  have hxv := hatVtx_xk (hcmp k n hn) hn hx
  have hxv' := hatVtx_xk (hcmp k' n' hn') hn' hx'
  have hv := hatVtx_of_isInfGeodesic (hcmp k n hn) hxv hp.1 i hi
  have hv' := hatVtx_of_isInfGeodesic (hcmp k' n' hn') hxv' hp'.1 j hj
  have h1 := hsuf k n hn x p hxv hp i v hi
  have h2 := hsuf k' n' hn' x' p' hxv' hp' j v hj
  obtain ⟨u, -, hu⟩ := hex k n hn v hv
  have := (hu _ h1).trans (hu _ h2).symm
  exact congrFun this t

section Visit

variable {ζ : ℕ → Step}

/-- The vertices along an infinite geodesic: a path from the start to each head, all of whose vertices are
among the first vertices of the geodesic. -/
theorem path_along {X : XDPKind} {x : ℕ} {p : ℕ → ℕ} (hp : IsInfGeodesic X ζ x p) :
    ∃ t : ℕ → ℕ, t 0 = x ∧ (∀ i, edgeEnd ζ (p i) false = some (t i)) ∧
      (∀ i, edgeEnd ζ (p i) true = some (t (i + 1))) ∧
      ∀ n, ∃ r : Quiver.Path (hpOf ζ x) (hpOf ζ (t n)), ∀ w ∈ r.vertices, ∃ a ≤ n, w = hpOf ζ (t a) := by
  obtain ⟨h0, h1, h2⟩ := hp
  have hex : ∀ i, ∃ w, edgeEnd ζ (p i) false = some w := fun i => by
    obtain ⟨u, v, hu, -⟩ := h2 i i le_rfl
    exact ⟨u, hu⟩
  choose t ht using hex
  have hth : ∀ i, edgeEnd ζ (p i) true = some (t (i + 1)) := fun i => by
    rw [(h1 i).2]; exact ht (i + 1)
  have t0 : t 0 = x := Option.some.inj ((ht 0).symm.trans h0)
  refine ⟨t, t0, ht, hth, fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨t0 ▸ Quiver.Path.nil, fun w hw => ⟨0, le_rfl, ?_⟩⟩
    subst t0
    simpa [Quiver.Path.vertices] using hw
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    let e : hpOf ζ (t n) ⟶ hpOf ζ (t (n + 1)) := ⟨p n, (h1 n).1, ht n, hth n⟩
    refine ⟨r.cons e, fun w hw => ?_⟩
    rw [Quiver.Path.mem_vertices_cons] at hw
    rcases hw with hw | hw
    · obtain ⟨a, ha, rfl⟩ := hr w hw
      exact ⟨a, by omega, rfl⟩
    · exact ⟨n + 1, le_rfl, hw⟩

/-- If a vertex `z ≠ x` separates `x` from all but finitely many vertices, every infinite geodesic from `x`
has an edge ending at `z`. -/
theorem visits_of_finite_avoid {X : XDPKind} {x : ℕ} {p : ℕ → ℕ} (hp : IsInfGeodesic X ζ x p) {z : ℕ}
    (hz : z ≠ x) (hfin : (AvoidSet (hpOf ζ x) (hpOf ζ z)).Finite) :
    ∃ i, edgeEnd ζ (p i) true = some z := by
  obtain ⟨t, t0, ht, hth, hpath⟩ := path_along hp
  have hinj : Function.Injective (fun i : ℕ => hpOf ζ (t (i + 1))) := by
    intro i j h
    have h' : t (i + 1) = t (j + 1) := h
    exact isInfGeodesic_head_injective hp (hth i) (h' ▸ hth j)
  have hex : ∃ i, hpOf ζ (t (i + 1)) ∉ AvoidSet (hpOf ζ x) (hpOf ζ z) := by
    by_contra hall
    push Not at hall
    exact (Set.infinite_range_of_injective hinj) (hfin.subset (by rintro _ ⟨i, rfl⟩; exact hall i))
  obtain ⟨i, hi⟩ := hex
  obtain ⟨r, hr⟩ := hpath (i + 1)
  have hz' := forall_mem_of_not_mem_avoid hi r
  obtain ⟨a, -, ha⟩ := hr _ hz'
  cases a with
  | zero => exact absurd (by rw [t0] at ha; exact ha) hz
  | succ a => exact ⟨a, by rw [hth a]; exact congrArg some ha.symm⟩

end Visit

/-- **An infinite geodesic from `x_l` visits every common cut vertex** (from a certain one on). -/
theorem ae_infGeodesic_visits_cut (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ K : ℕ, ∃ v : ℕ → HalfPlane (shiftSeq ξ 0), Function.Injective v ∧
      ∀ (l : ℤ) (x : ℕ), -(K : ℤ) ≤ l → l ≤ K → xk (shiftSeq ξ 0) l = some x →
        ∀ p : ℕ → ℕ, IsInfGeodesic X (shiftSeq ξ 0) x p →
          ∀ m : ℕ, ∃ i : ℕ, edgeEnd (shiftSeq ξ 0) (p i) true = some (hpNat (v m)) := by
  filter_upwards [common_cuts W] with ξ hcut K
  obtain ⟨v, hinj, -, hfin⟩ := hcut K
  -- drop the finitely many cut vertices that are boundary vertices `x_l`, `-K ≤ l ≤ K`
  have hS : {z : ℕ | ∃ l ∈ Finset.Icc (-(K : ℤ)) K, xk (shiftSeq ξ 0) l = some z}.Finite := by
    refine ((Finset.Icc (-(K : ℤ)) K).finite_toSet.image fun l => (xk (shiftSeq ξ 0) l).getD 0).subset ?_
    rintro z ⟨l, hl, hz⟩
    exact ⟨l, hl, by simp [hz]⟩
  have hbad : {m : ℕ | ∃ z, (∃ l ∈ Finset.Icc (-(K : ℤ)) K, xk (shiftSeq ξ 0) l = some z) ∧
      v m = hpOf (shiftSeq ξ 0) z}.Finite := by
    refine (hS.image (hpOf (shiftSeq ξ 0))).preimage hinj.injOn |>.subset ?_
    rintro m ⟨z, hz, hm⟩
    exact ⟨z, hz, hm.symm⟩
  obtain ⟨B, hB⟩ := hbad.bddAbove
  refine ⟨fun m => v (m + (B + 1)), fun a b h => ?_, fun l x hl1 hl2 hx p hp m => ?_⟩
  · have := hinj h
    omega
  · obtain ⟨n, x', -, hx', hf⟩ := hfin (m + (B + 1)) l hl1 hl2
    have hxx : x' = x := Option.some.inj (hx'.symm.trans hx)
    subst hxx
    have hne : hpNat (v (m + (B + 1))) ≠ x' := by
      intro h
      have := hB (show m + (B + 1) ∈ _ from ⟨x', ⟨l, Finset.mem_Icc.2 ⟨hl1, hl2⟩, hx⟩, h.symm ▸ rfl⟩)
      omega
    exact visits_of_finite_avoid hp hne hf.2

end BipolarBusemann.Internal.Section4

end
