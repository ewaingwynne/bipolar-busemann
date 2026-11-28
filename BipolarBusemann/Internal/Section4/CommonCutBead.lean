module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CommonCutTransfer

/-!
# The cut vertices of `M̂_{τ_l,∞}` seen in `M_{0,∞}`: finite complements and additivity (packet B6b)

For `n = τ_l` (so `x_l = λ_n^-`, `hatSrc ξ n`), the QB1 cut vertices of `M̂_{n,∞}` become vertices
`hatCutVtx ξ n j` of `H0 = HalfPlane (shiftSeq ξ 0)`.  This file proves (S16.2, second half), for every `j`:

* `hatCutVtx_reach`: `x_l` reaches `hatCutVtx ξ n j` in `H0`;
* `path_visits_hatCut`: every directed path of `H0` from `x_l` to a vertex outside the finite set
  `hatBeadSet ξ n j` visits `hatCutVtx ξ n j`;
* `path_avoiding_subset`, `path_avoiding_finite`: only finitely many vertices of `H0` are reachable from `x_l`
  by a path avoiding `hatCutVtx ξ n j`;
* `hatCut_xdp_add_of_not_mem`: additivity of both extremal distances through `hatCutVtx ξ n j`.

All distances name the carrier `HalfPlane (shiftSeq ξ 0)` (ERRATA R6).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

/-- The vertex `x_l = λ_n^-` of `M_{0,∞}` (for `n = τ_l`). -/
def hatSrc (ξ : ℤ → Step) (n : ℕ) : HalfPlane (shiftSeq ξ 0) :=
  hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false)

/-- The `j`-th cut vertex of `M̂_{n,∞}` (QB1), as a vertex of the quiver of `M̂_{n,∞}`. -/
def hatCut (ξ : ℤ → Step) (n j : ℕ) : QV ξ n :=
  ⟨qbCutVtx (Zhat (shiftSeq ξ (n : ℤ))) j, qbM (Zhat (shiftSeq ξ (n : ℤ))) j + 1, false, rfl⟩

/-- The `j`-th cut vertex of `M̂_{n,∞}`, as a vertex of `M_{0,∞}`. -/
def hatCutVtx (ξ : ℤ → Step) (n j : ℕ) : HalfPlane (shiftSeq ξ 0) :=
  (hatToHalf0 ξ n (hatCut ξ n j)).1

/-- The vertices of the `j`-th bead of `M̂_{n,∞}`, as vertices of `M_{0,∞}`. -/
def hatBeadSet (ξ : ℤ → Step) (n j : ℕ) : Set (HalfPlane (shiftSeq ξ 0)) :=
  (fun b : QV ξ n => (hatToHalf0 ξ n b).1) ''
    {b : QV ξ n | hpNat b.1 < qbBead (Zhat (shiftSeq ξ (n : ℤ))) j}

theorem hatSrc_eq_root (c : HatCtx ξ n) : (hatToHalf0 ξ n (hatRoot ξ n)).1 = hatSrc ξ n :=
  hatToHalf0_root c

theorem hatBeadSet_finite (ξ : ℤ → Step) (n j : ℕ) : (hatBeadSet ξ n j).Finite := by
  refine Set.Finite.image _ ?_
  have : {b : QV ξ n | hpNat b.1 < qbBead (Zhat (shiftSeq ξ (n : ℤ))) j} =
      (fun b : QV ξ n => hpNat b.1) ⁻¹' Set.Iio (qbBead (Zhat (shiftSeq ξ (n : ℤ))) j) := rfl
  rw [this]
  exact (Set.finite_Iio _).preimage (fun a _ b _ h => Subtype.ext h)

theorem hatCutVtx_injective (c : HatCtx ξ n) : Function.Injective (hatCutVtx ξ n) := by
  intro i j h
  have h1 : hatToHalf0 ξ n (hatCut ξ n i) = hatToHalf0 ξ n (hatCut ξ n j) := Subtype.ext h
  have h2 := hatToHalf0_inj c.hL c.hR h1
  exact qbCut_injective c.hg (congrArg Subtype.val h2)

/-- Reachability in `M̂_{n,∞}` from a vertex reachable from the root transfers to `M_{0,∞}`. -/
theorem reach_image_from_hat (c : HatCtx ξ n) {a b : QV ξ n}
    (ha : (hatPlaneVtx ξ (n : ℤ) a : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ))
    (h : Nonempty (Quiver.Path a b)) :
    Nonempty (Quiver.Path (hatToHalf0 ξ n a).1 (hatToHalf0 ξ n b).1) := by
  classical
  let U := usedHPEmbHalf (shiftSeq ξ 0)
  let B := halfToPlaneQEmb (halfToPlaneAt ξ 0)
  let A := hatRestrQEmb c.hL c.hR c.hlink
  have hS := hatReach_outClosed c.hO c.hV c.hA c.h213 c.hmin
  have hArt : ∀ a : QV ξ n, A.f a = RestrQ.mk (PlaneArrowIn ξ {t : ℤ | 0 ≤ t} (hatEdges ξ (n : ℤ)))
      (B.f (hatToHalf0 ξ n a) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) := by
    intro a
    rw [hatRestrQEmb_f]
    congr 1
    exact (hatToHalf0_plane c.hL c.hR a).symm
  have h1 : Nonempty (Quiver.Path (A.f a) (A.f b)) := (A.nonempty_path_iff _ _).2 h
  rw [hArt, hArt] at h1
  have hroot : (B.f (hatToHalf0 ξ n a) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈
      hatReachSet ξ (n : ℤ) := by
    rw [hatToHalf0_plane c.hL c.hR]; exact ha
  have h2 := (RestrQ.nonempty_path_iff hS hroot (B.f (hatToHalf0 ξ n b))).2 h1
  have h3 := (B.nonempty_path_iff _ _).1 h2
  exact (U.nonempty_path_iff _ _).2 h3

/-- Reachability in `M̂_{n,∞}` from the root transfers to `M_{0,∞}`. -/
theorem reach_image_hat (c : HatCtx ξ n) {a : QV ξ n} (h : Nonempty (Quiver.Path (hatRoot ξ n) a)) :
    Nonempty (Quiver.Path (hatSrc ξ n) (hatToHalf0 ξ n a).1) := by
  have := reach_image_from_hat c (hatRoot_mem c) h
  rw [hatSrc_eq_root c] at this
  exact this

theorem hatCut_reach_Q (c : HatCtx ξ n) (j : ℕ) :
    Nonempty (Quiver.Path (hatRoot ξ n) (hatCut ξ n j)) := by
  have hx : hpNat (hatRoot ξ n).1 < qbBead (Zhat (shiftSeq ξ (n : ℤ))) j := by
    have := qbBead_gt c.hg j
    have h0 : hpNat (hatRoot ξ n).1 = 0 := endId_zero_false (Zhat (shiftSeq ξ (n : ℤ)))
    omega
  have := qb_reach_cut c.hg (j := j) (x := (hatRoot ξ n).1) hx
  exact ((usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).nonempty_path_iff (hatRoot ξ n) (hatCut ξ n j)).1
    this

/-- `x_l` reaches the `j`-th cut vertex of `M̂_{τ_l,∞}` in `M_{0,∞}`. -/
theorem hatCutVtx_reach (c : HatCtx ξ n) (j : ℕ) :
    Nonempty (Quiver.Path (hatSrc ξ n) (hatCutVtx ξ n j)) :=
  reach_image_hat c (hatCut_reach_Q c j)

/-- Every vertex of `M_{0,∞}` reachable from `x_l` is a vertex of `M̂_{n,∞}`. -/
theorem reach_surj (c : HatCtx ξ n) {w : HalfPlane (shiftSeq ξ 0)}
    (h : Nonempty (Quiver.Path (hatSrc ξ n) w)) : ∃ b : QV ξ n, (hatToHalf0 ξ n b).1 = w := by
  obtain ⟨p⟩ := h
  obtain ⟨b, -, hb, -⟩ := lift_path_hat c p
  exact ⟨b, hb⟩

/-- **Finite complement (S16.2).**  A path of `M_{0,∞}` from `x_l` to a vertex outside the finite bead set of
the `j`-th cut vertex of `M̂_{τ_l,∞}` visits that cut vertex. -/
theorem path_visits_hatCut (c : HatCtx ξ n) (j : ℕ) {w : HalfPlane (shiftSeq ξ 0)}
    (hw : w ∉ hatBeadSet ξ n j) (p : Quiver.Path (hatSrc ξ n) w) :
    hatCutVtx ξ n j ∈ p.vertices := by
  obtain ⟨b, q, hbw, hq⟩ := lift_path_hat c p
  have hb : qbBead (Zhat (shiftSeq ξ (n : ℤ))) j ≤ hpNat b.1 := by
    by_contra hlt
    exact hw ⟨b, Nat.lt_of_not_ge hlt, hbw⟩
  have hx : hpNat (hatRoot ξ n).1 < qbBead (Zhat (shiftSeq ξ (n : ℤ))) j := by
    have := qbBead_gt c.hg j
    have h0 : hpNat (hatRoot ξ n).1 = 0 := endId_zero_false (Zhat (shiftSeq ξ (n : ℤ)))
    omega
  have hv := qb_path_visits c.hg hx hb ((usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).mapPath q)
  have key := QEmb.vertices_mapPath (usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))) q
  have hv' : qbCutVtx (Zhat (shiftSeq ξ (n : ℤ))) j ∈
      q.vertices.map (usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).f := by
    rw [← key]; exact hv
  obtain ⟨y, hy, hyc⟩ := List.mem_map.1 hv'
  have : y = hatCut ξ n j := Subtype.ext hyc
  subst this
  exact hq _ hy

theorem path_avoiding_subset (c : HatCtx ξ n) (j : ℕ) :
    {w : HalfPlane (shiftSeq ξ 0) |
        ∃ p : Quiver.Path (hatSrc ξ n) w, hatCutVtx ξ n j ∉ p.vertices} ⊆ hatBeadSet ξ n j := by
  rintro w ⟨p, hp⟩
  by_contra hw
  exact hp (path_visits_hatCut c j hw p)

/-- **Finite complement (S16.2).**  Only finitely many vertices of `M_{0,∞}` are reachable from `x_l` by a
directed path avoiding the `j`-th cut vertex of `M̂_{τ_l,∞}`. -/
theorem path_avoiding_finite (c : HatCtx ξ n) (j : ℕ) :
    {w : HalfPlane (shiftSeq ξ 0) |
        ∃ p : Quiver.Path (hatSrc ξ n) w, hatCutVtx ξ n j ∉ p.vertices}.Finite :=
  (hatBeadSet_finite ξ n j).subset (path_avoiding_subset c j)

/-- **Additivity of both extremal distances through the `j`-th cut vertex (S16.3 ingredient).** -/
theorem hatCut_xdp_add_of_not_mem (c : HatCtx ξ n) (X : XDPKind) (j : ℕ)
    {w : HalfPlane (shiftSeq ξ 0)} (hw : Nonempty (Quiver.Path (hatSrc ξ n) w))
    (hwn : w ∉ hatBeadSet ξ n j) :
    XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hatSrc ξ n) w =
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hatSrc ξ n) (hatCutVtx ξ n j) +
        XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hatCutVtx ξ n j) w := by
  obtain ⟨p⟩ := hw
  obtain ⟨b, q, hbw, -⟩ := lift_path_hat c p
  have hb : qbBead (Zhat (shiftSeq ξ (n : ℤ))) j ≤ hpNat b.1 := by
    by_contra hlt
    exact hwn ⟨b, Nat.lt_of_not_ge hlt, hbw⟩
  have hx : hpNat (hatRoot ξ n).1 < qbBead (Zhat (shiftSeq ξ (n : ℤ))) j := by
    have := qbBead_gt c.hg j
    have h0 : hpNat (hatRoot ξ n).1 = 0 := endId_zero_false (Zhat (shiftSeq ξ (n : ℤ)))
    omega
  have hadd := qb_xdp_add c.hg X hx hb
  have hc := hatReach_of_path c (hatCut_reach_Q c j).some (hatRoot_mem c)
  have e1 := hat_dist_half0 c.hL c.hR c.hlink c.hO c.hV c.hA c.h213 c.hmin X (hatRoot ξ n) b
    (hatRoot_mem c)
  have e2 := hat_dist_half0 c.hL c.hR c.hlink c.hO c.hV c.hA c.h213 c.hmin X (hatRoot ξ n)
    (hatCut ξ n j) (hatRoot_mem c)
  have e3 := hat_dist_half0 c.hL c.hR c.hlink c.hO c.hV c.hA c.h213 c.hmin X (hatCut ξ n j) b hc
  have U := (usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).dist
  have u1 := U X (hatRoot ξ n) b
  have u2 := U X (hatRoot ξ n) (hatCut ξ n j)
  have u3 := U X (hatCut ξ n j) b
  have hsrc := hatSrc_eq_root c
  rw [← hbw, ← hsrc]
  change XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hatToHalf0 ξ n (hatRoot ξ n)).1
      (hatToHalf0 ξ n b).1 = XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X
        (hatToHalf0 ξ n (hatRoot ξ n)).1 (hatToHalf0 ξ n (hatCut ξ n j)).1 +
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hatToHalf0 ξ n (hatCut ξ n j)).1
        (hatToHalf0 ξ n b).1
  rw [← e1, ← e2, ← e3, ← u1, ← u2, ← u3]
  exact hadd

end BipolarBusemann.Internal.Section4

end
