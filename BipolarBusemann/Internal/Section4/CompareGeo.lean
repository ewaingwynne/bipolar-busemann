module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CompareBase
public import BipolarBusemann.Frozen.Quadrant.IsInfGeodesic

/-!
# Comparison of `M_{0,∞}` and `M̂_{n,∞}` (packet C3a), part 2: infinite geodesics

For `ζ' = shiftSeq ξ n`, `ẑ = Zhat ζ'`, `ζ₀ = shiftSeq ξ 0` and a vertex `a` of `M(ẑ)` reachable from the root of
`M̂_{n,∞}` (`HatReach`):

* `hat_dist`: `XDP` distances in `HalfPlane ẑ` and in `HalfPlane ζ₀` agree on endpoints of edges;
* `isInfGeodesic_hat_to_half`: an infinite geodesic of `M(ẑ)` from `a` is, through `hatEdgeId`, an infinite
  geodesic of `M_{0,∞}` from the corresponding vertex;
* `isInfGeodesic_half_to_hat`: every infinite geodesic of `M_{0,∞}` from that vertex arises this way
  (all directed paths from a vertex of `M̂` stay in `M̂`: Lemma 4.2 / BG25 Lemma 5.2).

The carriers are named explicitly: `XDPKind.dist (V := HalfPlane (Zhat (shiftSeq ξ n)))` and
`XDPKind.dist (V := HalfPlane (shiftSeq ξ 0))`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

section

variable {ξ : ℤ → Step} {n : ℕ}

/-- The used vertex id `endId ẑ k σ` of `M(ẑ)`. -/
def usedEnd (ξ : ℤ → Step) (n : ℕ) (k : ℕ) (σ : Bool) : UsedHP (Zhat (shiftSeq ξ (n : ℤ))) :=
  ⟨endId (Zhat (shiftSeq ξ (n : ℤ))) k σ, k, σ, rfl⟩

/-- A vertex of `M(ẑ)` whose plane vertex is reachable from `λ_n^-` inside `M̂_{n,∞}`. -/
def HatReach (ξ : ℤ → Step) (n : ℕ) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) : Prop :=
  (hatPlaneVtx ξ (n : ℤ) a : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ)

variable (hc : CmpCtx ξ n)

include hc in
theorem hatReach_head {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))} (ha : HatReach ξ n a) {k : ℕ}
    (hk : endId (Zhat (shiftSeq ξ (n : ℤ))) k false = a.1) : HatReach ξ n (usedEnd ξ n k true) := by
  have e1 := hatPlaneVtx_eq hc.hL hc.hR (u := a) hk
  have e2 := hatPlaneVtx_eq hc.hL hc.hR (u := usedEnd ξ n k true) (i := k) (σ := true) rfl
  have hE : (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) k : ℕ) ∈ hatEdges ξ (n : ℤ) :=
    (hc.hlink _).1 (canon_lam_S1c hc.hL hc.hR k)
  unfold HatReach at ha ⊢
  rw [e1] at ha
  show ReflTransGen (HatStep ξ (n : ℤ)) _ (hatPlaneVtx ξ (n : ℤ) (usedEnd ξ n k true))
  rw [e2]
  exact ha.tail ⟨_, hE, rfl, rfl⟩

include hc in
theorem hat_dist (X : XDPKind) (k k' : ℕ) (σ σ' : Bool) (hr : HatReach ξ n (usedEnd ξ n k σ)) :
    XDPKind.dist (V := HalfPlane (Zhat (shiftSeq ξ (n : ℤ)))) X
        (endId (Zhat (shiftSeq ξ (n : ℤ))) k σ) (endId (Zhat (shiftSeq ξ (n : ℤ))) k' σ') =
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X
        (endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) k) σ)
        (endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) k') σ') := by
  have h1 := (usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).dist X (usedEnd ξ n k σ) (usedEnd ξ n k' σ')
  have h2 := hat_dist_half0 hc.hL hc.hR hc.hlink hc.hO hc.hV hc.hA hc.h213 (plane_hmin hc.hmin) X
    (usedEnd ξ n k σ) (usedEnd ξ n k' σ') hr
  have e1 := hatToHalf0_endId hc (usedEnd ξ n k σ) k σ rfl
  have e2 := hatToHalf0_endId hc (usedEnd ξ n k' σ') k' σ' rfl
  rw [e1, e2] at h2
  exact h1.trans h2

include hc in
/-- A single edge of `M_{0,∞}` whose tail is reachable from `λ_n^-` inside `M̂_{n,∞}` is an edge of `M̂_{n,∞}`. -/
theorem half_edge_in_hat {k : ℕ}
    (hr : ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false))
      (Quot.mk (Glue ξ) ((k : ℤ), false))) :
    n ≤ k ∧ (k : ℤ) ∈ hatEdges ξ (n : ℤ) := by
  have hkn : (n : ℤ) ≤ (k : ℤ) := by
    by_contra hlt
    push Not at hlt
    have heq := hat_reach_no_past hc.hO hc.hV hc.hA hc.h213 hlt rfl hr
    have hkn' : k < n := by exact_mod_cast hlt
    refine hc.hmin k hkn' ?_
    exact (quot_eq_iff_endId ξ 0 k n false false).1 (by rw [zero_add, zero_add]; exact heq)
  refine ⟨by exact_mod_cast hkn, ?_⟩
  exact ((lemma42_edges hc.hO hc.hV hc.hA (n : ℤ) hc.h213 (t := (k : ℤ))).2
    ⟨hkn, hatReach_pStep hr⟩)

include hc in
/-- The indices of the edges of an infinite path of `M(ẑ)` from a reachable vertex, with reachable tails. -/
theorem path_idx {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))} (ha : HatReach ξ n a) {p : ℕ → ℕ}
    (h1 : edgeEnd (Zhat (shiftSeq ξ (n : ℤ))) (p 0) false = some a.1)
    (h2 : ∀ i, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (p i) ∧
      edgeEnd (Zhat (shiftSeq ξ (n : ℤ))) (p i) true = edgeEnd (Zhat (shiftSeq ξ (n : ℤ))) (p (i + 1)) false) :
    ∀ i, ∃ k, p i = lamId (Zhat (shiftSeq ξ (n : ℤ))) k ∧ HatReach ξ n (usedEnd ξ n k false) := by
  intro i
  induction i with
  | zero =>
    obtain ⟨k, hk⟩ := (h2 0).1
    refine ⟨k, hk.symm, ?_⟩
    rw [← hk, edgeEnd_lamId] at h1
    have : usedEnd ξ n k false = a := Subtype.ext (Option.some.inj h1)
    rw [this]
    exact ha
  | succ i ih =>
    obtain ⟨k, hk, hr⟩ := ih
    obtain ⟨k', hk'⟩ := (h2 (i + 1)).1
    refine ⟨k', hk'.symm, ?_⟩
    have e := (h2 i).2
    rw [hk, ← hk', edgeEnd_lamId, edgeEnd_lamId] at e
    have : usedEnd ξ n k' false = usedEnd ξ n k true := Subtype.ext (Option.some.inj e).symm
    rw [this]
    exact hatReach_head hc hr rfl

include hc in
/-- **Geodesics of `M(ẑ)` are geodesics of `M_{0,∞}`.** -/
theorem isInfGeodesic_hat_to_half (X : XDPKind) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))))
    (ha : HatReach ξ n a) (p : ℕ → ℕ) (h : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 p) :
    IsInfGeodesic X (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 (fun i => hatEdgeId ξ n (p i)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hidx := path_idx hc ha h1 h2
  refine ⟨?_, fun i => ?_, fun a' b hab => ?_⟩
  · obtain ⟨k, hk, -⟩ := hidx 0
    have e1 : endId (Zhat (shiftSeq ξ (n : ℤ))) k false = a.1 := by
      rw [hk, edgeEnd_lamId] at h1
      exact Option.some.inj h1
    show edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (p 0)) false = _
    rw [hk, hatEdgeId_lam, edgeEnd_lamId, hatToHalf0_endId hc a k false e1]
  · obtain ⟨k, hk, -⟩ := hidx i
    obtain ⟨k', hk', -⟩ := hidx (i + 1)
    refine ⟨?_, ?_⟩
    · show IsActiveEdge (shiftSeq ξ 0) (hatEdgeId ξ n (p i))
      rw [hk, hatEdgeId_lam]
      exact ⟨_, rfl⟩
    · have e := (h2 i).2
      rw [hk, hk', edgeEnd_lamId, edgeEnd_lamId] at e
      have e' := Option.some.inj e
      show edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (p i)) true =
        edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (p (i + 1))) false
      rw [hk, hk', hatEdgeId_lam, hatEdgeId_lam, edgeEnd_lamId, edgeEnd_lamId]
      congr 1
      exact (endId0_iff ξ n _ _ _ _).2 ((canon_endId_iff hc.hL hc.hR _ _ _ _).2 e')
  · obtain ⟨u, v, hu, hv, hd⟩ := h3 a' b hab
    obtain ⟨ka, hka, hra⟩ := hidx a'
    obtain ⟨kb, hkb, -⟩ := hidx b
    refine ⟨endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) ka) false,
      endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) kb) true, ?_, ?_, ?_⟩
    · show edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (p a')) false = _
      rw [hka, hatEdgeId_lam, edgeEnd_lamId]
    · show edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (p b)) true = _
      rw [hkb, hatEdgeId_lam, edgeEnd_lamId]
    · rw [hka, edgeEnd_lamId] at hu
      rw [hkb, edgeEnd_lamId] at hv
      obtain rfl := Option.some.inj hu
      obtain rfl := Option.some.inj hv
      rw [← hat_dist hc X ka kb false true hra]
      exact hd

include hc in
/-- An edge `λ_t` of `M̂_{n,∞}` is the `j`-th edge of `M(ẑ)`: `t = n + jdict ζ' j`. -/
theorem exists_hatIdx {t : ℕ} (hn : n ≤ t) (ht : (t : ℤ) ∈ hatEdges ξ (n : ℤ)) :
    ∃ j, t = n + jdict (shiftSeq ξ (n : ℤ)) j := by
  have hs : S1c (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) (t - n)) := by
    rw [hc.hlink]
    have : (n : ℤ) + ((t - n : ℕ) : ℤ) = (t : ℤ) := by omega
    rw [this]
    exact ht
  obtain ⟨j, hj⟩ := canon_surj hc.hL hc.hR ⟨t - n, rfl⟩ hs
  have := KState.lamId_inj _ hj
  exact ⟨j, by omega⟩

include hc in
/-- The indices of the edges of an infinite path of `M_{0,∞}` from a vertex of `M̂_{n,∞}`: each edge is `λ̂_j`
for some `j`, with tail reachable from the root of `M̂_{n,∞}`. -/
theorem half_path_idx {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))} (ha : HatReach ξ n a) {p : ℕ → ℕ}
    (h1 : edgeEnd (shiftSeq ξ 0) (p 0) false = some (hatToHalf0 ξ n a).1)
    (h2 : ∀ i, IsActiveEdge (shiftSeq ξ 0) (p i) ∧
      edgeEnd (shiftSeq ξ 0) (p i) true = edgeEnd (shiftSeq ξ 0) (p (i + 1)) false) :
    ∀ i, ∃ j, p i = lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) j) ∧
      HatReach ξ n (usedEnd ξ n j false) := by
  have key : ∀ i, ∃ t : ℕ, p i = lamId (shiftSeq ξ 0) t ∧
      ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false))
        (Quot.mk (Glue ξ) ((t : ℤ), false)) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨t, ht⟩ := (h2 0).1
      refine ⟨t, ht.symm, ?_⟩
      rw [← ht, edgeEnd_lamId] at h1
      have e1 := Option.some.inj h1
      have e2 := hatToHalf0_plane hc.hL hc.hR a
      have e3 : (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f (hatToHalf0 ξ n a) =
          (Quot.mk (Glue ξ) ((t : ℤ), false) : Vtx ξ) := by
        show planeVtxOf ξ 0 (hatToHalf0 ξ n a).1 = _
        rw [← e1, planeVtxOf_endId, zero_add]
      rw [e3] at e2
      have h' : ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false) : Vtx ξ)
          (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ) := ha
      rw [← e2] at h'
      exact h'
    | succ i ih =>
      obtain ⟨t, hp, hr⟩ := ih
      obtain ⟨t', ht'⟩ := (h2 (i + 1)).1
      refine ⟨t', ht'.symm, ?_⟩
      have e := (h2 i).2
      rw [hp, ← ht', edgeEnd_lamId, edgeEnd_lamId] at e
      have e' := Option.some.inj e
      obtain ⟨hn, ht⟩ := half_edge_in_hat hc hr
      have : (Quot.mk (Glue ξ) ((t' : ℤ), false) : Vtx ξ) = Quot.mk (Glue ξ) ((t : ℤ), true) := by
        have h5 := congrArg (planeVtxOf ξ 0) e'
        rw [planeVtxOf_endId, planeVtxOf_endId, zero_add, zero_add] at h5
        exact h5.symm
      rw [this]
      exact hr.tail ⟨(t : ℤ), ht, rfl, rfl⟩
  intro i
  obtain ⟨t, hp, hr⟩ := key i
  obtain ⟨hn, ht⟩ := half_edge_in_hat hc hr
  obtain ⟨j, hj⟩ := exists_hatIdx hc hn ht
  refine ⟨j, by rw [hp, ← hj], ?_⟩
  unfold HatReach
  rw [hatPlaneVtx_eq hc.hL hc.hR (u := usedEnd ξ n j false) (i := j) (σ := false) rfl]
  have : (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ) = (t : ℤ) := by rw [hj]; push_cast; ring
  rw [this]
  exact hr

include hc in
/-- **Geodesics of `M_{0,∞}` from a vertex of `M̂_{n,∞}` come from geodesics of `M(ẑ)`.** -/
theorem isInfGeodesic_half_to_hat (X : XDPKind) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))))
    (ha : HatReach ξ n a) (p : ℕ → ℕ) (h : IsInfGeodesic X (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 p) :
    ∃ q : ℕ → ℕ, (∀ i, p i = hatEdgeId ξ n (q i)) ∧
      IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hidx := half_path_idx hc ha h1 h2
  choose j hj hr using hidx
  refine ⟨fun i => lamId (Zhat (shiftSeq ξ (n : ℤ))) (j i), fun i => ?_, ?_, fun i => ?_, ?_⟩
  · rw [hatEdgeId_lam]; exact hj i
  · -- start
    have e1 : edgeEnd (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) (j 0))) false =
        some (hatToHalf0 ξ n a).1 := by rw [← hj 0]; exact h1
    rw [edgeEnd_lamId] at e1
    have e2 := hatToHalf0_endId hc (usedEnd ξ n (j 0) false) (j 0) false rfl
    have e3 : hatToHalf0 ξ n (usedEnd ξ n (j 0) false) = hatToHalf0 ξ n a :=
      Subtype.ext (e2.trans (Option.some.inj e1))
    have e4 := hatToHalf0_inj hc.hL hc.hR e3
    rw [edgeEnd_lamId]
    exact congrArg some (congrArg Subtype.val e4)
  · exact ⟨⟨_, rfl⟩, by
      have e := (h2 i).2
      rw [hj i, hj (i + 1), edgeEnd_lamId, edgeEnd_lamId] at e
      have e' := Option.some.inj e
      rw [edgeEnd_lamId, edgeEnd_lamId]
      congr 1
      exact (canon_endId_iff hc.hL hc.hR _ _ _ _).1 ((endId0_iff ξ n _ _ _ _).1 e')⟩
  · intro a' b hab
    obtain ⟨u, v, hu, hv, hd⟩ := h3 a' b hab
    refine ⟨endId (Zhat (shiftSeq ξ (n : ℤ))) (j a') false, endId (Zhat (shiftSeq ξ (n : ℤ))) (j b) true,
      by rw [edgeEnd_lamId], by rw [edgeEnd_lamId], ?_⟩
    rw [hj a', edgeEnd_lamId] at hu
    rw [hj b, edgeEnd_lamId] at hv
    obtain rfl := Option.some.inj hu
    obtain rfl := Option.some.inj hv
    rw [hat_dist hc X (j a') (j b) false true (hr a')]
    exact hd
end

end BipolarBusemann.Internal.Section4

end
