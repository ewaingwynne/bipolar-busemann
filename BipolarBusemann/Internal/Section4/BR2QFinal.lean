module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BR2QTransfer

/-!
# BR2 at the quiver level (packet BR2+), part 6: transferred distances, Busemann functions, admissibility

Setting: `ξ : ℤ → Step`, `n : ℕ`, `ζ = shiftSeq ξ n`, `ζ₀ = shiftSeq ξ 0`.  Carriers (ERRATA R6):

* `UsedHP (Zhat ζ)`, the quiver of `M̂_{n,∞}` (built from the walk `Ẑ` of `M_{n,∞}`);
* `PlaneSubV ξ (hatEdges ξ n)`, the plane quiver of `M̂_{n,∞}`, and `PlaneSubV ξ {t | 0 ≤ t}`;
* `HalfPlane ζ₀`, the quiver of `M_{0,∞}`, with its BH1 dictionary `halfToPlaneAt ξ 0`.

`hatToHalf0 a ∈ UsedHP ζ₀` is the vertex of `M_{0,∞}` that is the vertex `a` of `M̂_{n,∞}`.  Under the link `hlink`
(see `BR2QPlane`) and the plane containment hypotheses (`hO hV hA h213 hmin`, all provided almost surely by
`contain_paths`' proof for `n = τ_k`), for starting vertices in `hatReachSet ξ n` (the vertices reachable from
`λ_n^-` in `M̂_{n,∞}`):

* `hat_dist_half0`, `hat_fin_half0`: `XDP` distances in `M̂_{n,∞}` and in `M_{0,∞}` agree;
* `hat_isBusemann_half0`, `hat_busemannExists_half0`: `IsBusemann`, `BusemannExists` agree;
* `hat_admissible_half0`: `Admissible` agrees.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation Classical BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

namespace QEmb
variable {V W : Type*} [Quiver V] [Quiver W]

/-- Admissibility is invariant under a quiver embedding, for sequences in `V`. -/
theorem admissible_comap_iff (e : QEmb V W) {K : Set ℤ} {u : ℤ → V} {w : ℕ+ → V} :
    Admissible (V := W) K (fun k => e.f (u k)) (fun j => e.f (w j)) ↔ Admissible (V := V) K u w := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Function.Injective.of_comp (f := e.f) h1, fun k hk => (h2 k hk).mono fun _ hj =>
      (e.nonempty_path_iff _ _).1 hj⟩
  · exact fun h => e.admissible_map h

end QEmb

section
variable {ξ : ℤ → Step} {n : ℕ}
  (hL : ∀ c : ℤ, ∃ n', Lw1 (shiftSeq ξ (n : ℤ)) n' ≤ c) (hR : ∀ c : ℤ, ∃ n', Rw2 (shiftSeq ξ (n : ℤ)) n' ≤ c)
  (hlink : ∀ k : ℕ, S1c (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) k) ↔
    (n : ℤ) + (k : ℤ) ∈ hatEdges ξ (n : ℤ))

/-- The vertex of `M_{0,∞}` that is the vertex `a` of `M̂_{n,∞}`. -/
def hatToHalf0 (ξ : ℤ → Step) (n : ℕ) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) :
    UsedHP (shiftSeq ξ 0) :=
  ⟨endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) (Classical.choose a.2))
    (Classical.choose (Classical.choose_spec a.2)),
    _, _, rfl⟩

include hL hR in
theorem hatToHalf0_plane (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) :
    (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f (hatToHalf0 ξ n a) = hatPlaneVtx ξ (n : ℤ) a := by
  have hi := Classical.choose_spec (Classical.choose_spec a.2)
  rw [hatPlaneVtx_eq hL hR hi]
  show planeVtxOf ξ 0 (endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) (Classical.choose a.2))
    (Classical.choose (Classical.choose_spec a.2))) = _
  rw [planeVtxOf_endId]
  congr 2
  push_cast
  ring

include hL hR in
theorem hatToHalf0_inj : Function.Injective (hatToHalf0 ξ n : UsedHP (Zhat (shiftSeq ξ (n : ℤ))) → _) := by
  intro a b h
  have := congrArg (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f h
  rw [hatToHalf0_plane hL hR, hatToHalf0_plane hL hR] at this
  exact hatPlaneVtx_inj hL hR this

theorem hatEdges_subset_nonneg (ξ : ℤ → Step) (n : ℕ) :
    hatEdges ξ (n : ℤ) ⊆ {t : ℤ | 0 ≤ t} := fun _ ht => le_trans (by positivity) ht.1

include hL hR hlink in
/-- `M̂_{n,∞}` embeds in the plane quiver of `M̂_{n,∞}`, viewed inside the restriction of `PlaneSubV ξ {t | 0 ≤ t}`. -/
def hatRestrQEmb :
    QEmb (UsedHP (Zhat (shiftSeq ξ (n : ℤ))))
      (RestrQ (PlaneSubV ξ {t : ℤ | 0 ≤ t})
        (PlaneArrowIn ξ {t : ℤ | 0 ≤ t} (hatEdges ξ (n : ℤ)))) :=
  (hatPlaneQEmb hL hR hlink).comp (subRestrQEmb ξ (hatEdges_subset_nonneg ξ n))

include hL hR hlink in
theorem hatRestrQEmb_f (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) :
    (hatRestrQEmb hL hR hlink).f a =
      RestrQ.mk (PlaneArrowIn ξ {t : ℤ | 0 ≤ t} (hatEdges ξ (n : ℤ)))
        (hatPlaneVtx ξ (n : ℤ) a : PlaneSubV ξ {t : ℤ | 0 ≤ t}) := rfl

variable (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (h213 : Sub213 ξ (n : ℤ))
  (hmin : ∀ s : ℤ, 0 ≤ s → s < (n : ℤ) →
    (Quot.mk (Glue ξ) (s, false) : Vtx ξ) ≠ Quot.mk (Glue ξ) ((n : ℤ), false))

include hL hR hlink hO hV hA h213 hmin in
/-- **Transferred distances.**  `XDP` distances in `M̂_{n,∞}` (computed in `UsedHP (Zhat (shiftSeq ξ n))`) equal
the distances in `M_{0,∞}` between the same vertices, for a starting vertex reachable from `λ_n^-`. -/
theorem hat_dist_half0 (X : XDPKind) (a b : UsedHP (Zhat (shiftSeq ξ (n : ℤ))))
    (ha : (hatPlaneVtx ξ (n : ℤ) a : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ)) :
    XDPKind.dist (V := UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) X a b =
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hatToHalf0 ξ n a).1 (hatToHalf0 ξ n b).1 := by
  have hS := hatReach_outClosed hO hV hA h213 hmin
  have h1 := halfToPlane_dist_eq (halfToPlaneAt ξ 0) X (hatToHalf0 ξ n a).1 (hatToHalf0 ξ n b).1
    (hatToHalf0 ξ n a).2 (hatToHalf0 ξ n b).2
  have h2 := (hatRestrQEmb hL hR hlink).dist X a b
  have h3 := RestrQ.dist_eq hS X ha (hatPlaneVtx ξ (n : ℤ) b : PlaneSubV ξ {t : ℤ | 0 ≤ t})
  have e1 : (halfToPlaneAt ξ 0).f (hatToHalf0 ξ n a).1 = hatPlaneVtx ξ (n : ℤ) a :=
    hatToHalf0_plane hL hR a
  have e2 : (halfToPlaneAt ξ 0).f (hatToHalf0 ξ n b).1 = hatPlaneVtx ξ (n : ℤ) b :=
    hatToHalf0_plane hL hR b
  rw [h1, e1, e2]
  exact h2.symm.trans h3.symm

include hL hR hlink hO hV hA h213 hmin in
theorem hat_fin_half0 (X : XDPKind) (a b : UsedHP (Zhat (shiftSeq ξ (n : ℤ))))
    (ha : (hatPlaneVtx ξ (n : ℤ) a : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ)) :
    XDPKind.fin? (V := UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) X a b =
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ 0)) X (hatToHalf0 ξ n a).1 (hatToHalf0 ξ n b).1 := by
  unfold XDPKind.fin?
  rw [hat_dist_half0 hL hR hlink hO hV hA h213 hmin X a b ha]

include hL hR hlink hO hV hA h213 hmin in
/-- **Transferred admissibility.**  A sequence in `M̂_{n,∞}` is admissible for `u` iff its image in `M_{0,∞}` is
admissible for the image of `u`, when `u k` is reachable from `λ_n^-` for `k ∈ K`. -/
theorem hat_admissible_half0 {K : Set ℤ} {u : ℤ → UsedHP (Zhat (shiftSeq ξ (n : ℤ)))}
    {w : ℕ+ → UsedHP (Zhat (shiftSeq ξ (n : ℤ)))}
    (hu : ∀ k ∈ K, (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ)) :
    Admissible (V := UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) K u w ↔
      Admissible (V := HalfPlane (shiftSeq ξ 0)) K (fun k => (hatToHalf0 ξ n (u k)).1)
        (fun j => (hatToHalf0 ξ n (w j)).1) := by
  have hS := hatReach_outClosed hO hV hA h213 hmin
  have hu' : ∀ k ∈ K, (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈
      hatReachSet ξ (n : ℤ) := hu
  have A := (hatRestrQEmb hL hR hlink).admissible_comap_iff (K := K) (u := u) (w := w)
  have B := RestrQ.admissible_iff hS (K := K)
    (u := fun k => (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t})) hu'
    (w := fun j => (hatPlaneVtx ξ (n : ℤ) (w j) : PlaneSubV ξ {t : ℤ | 0 ≤ t}))
  have C := (halfToPlaneQEmb (halfToPlaneAt ξ 0)).admissible_comap_iff (K := K)
    (u := fun k => hatToHalf0 ξ n (u k)) (w := fun j => hatToHalf0 ξ n (w j))
  have D := (usedHPEmbHalf (shiftSeq ξ 0)).admissible_comap_iff (K := K)
    (u := fun k => hatToHalf0 ξ n (u k)) (w := fun j => hatToHalf0 ξ n (w j))
  have e1 : (fun k => (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f (hatToHalf0 ξ n (u k))) =
      fun k => (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) :=
    funext fun k => hatToHalf0_plane hL hR _
  have e2 : (fun j => (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f (hatToHalf0 ξ n (w j))) =
      fun j => (hatPlaneVtx ξ (n : ℤ) (w j) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) :=
    funext fun j => hatToHalf0_plane hL hR _
  rw [e1, e2] at C
  exact A.symm.trans (B.symm.trans (C.trans D.symm))

include hL hR hlink hO hV hA h213 hmin in
/-- **Transferred Busemann functions.** -/
theorem hat_isBusemann_half0 (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (U : K → ℤ)
    (hu : ∀ k ∈ K, (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ)) :
    IsBusemann (V := UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) X K h0 u U ↔
      IsBusemann (V := HalfPlane (shiftSeq ξ 0)) X K h0 (fun k => (hatToHalf0 ξ n (u k)).1) U := by
  have hS := hatReach_outClosed hO hV hA h213 hmin
  have A := (hatRestrQEmb hL hR hlink).isBusemann_iff X K h0 u U
  have B := RestrQ.isBusemann_iff hS X K h0
    (fun k => (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t})) hu U
  have C := halfToPlane_isBusemann_iff (halfToPlaneAt ξ 0) X K h0
    (fun k => (hatToHalf0 ξ n (u k)).1) (fun k => (hatToHalf0 ξ n (u k)).2) U
  have e1 : (fun k => (halfToPlaneAt ξ 0).f (hatToHalf0 ξ n (u k)).1) =
      fun k => (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) :=
    funext fun k => hatToHalf0_plane hL hR _
  rw [e1] at C
  exact A.symm.trans (B.symm.trans C.symm)

include hL hR hlink hO hV hA h213 hmin in
/-- **Transferred existence of Busemann functions.** -/
theorem hat_busemannExists_half0 (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → UsedHP (Zhat (shiftSeq ξ (n : ℤ))))
    (hu : ∀ k ∈ K, (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ)) :
    BusemannExists (V := UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) X K h0 u ↔
      BusemannExists (V := HalfPlane (shiftSeq ξ 0)) X K h0
        (fun k => (hatToHalf0 ξ n (u k)).1) := by
  have hS := hatReach_outClosed hO hV hA h213 hmin
  have A := (hatRestrQEmb hL hR hlink).busemannExists_iff X K h0 u
  have B := RestrQ.busemannExists_iff hS X K h0
    (fun k => (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t})) hu
  have C := halfToPlane_busemannExists_iff (halfToPlaneAt ξ 0) X K h0
    (fun k => (hatToHalf0 ξ n (u k)).1) (fun k => (hatToHalf0 ξ n (u k)).2)
  have e1 : (fun k => (halfToPlaneAt ξ 0).f (hatToHalf0 ξ n (u k)).1) =
      fun k => (hatPlaneVtx ξ (n : ℤ) (u k) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) :=
    funext fun k => hatToHalf0_plane hL hR _
  rw [e1] at C
  exact A.symm.trans (B.symm.trans C.symm)

end

end BipolarBusemann.Internal.Section4

end
