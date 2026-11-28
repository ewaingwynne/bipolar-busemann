module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm16Core
public import BipolarBusemann.Internal.Section4.Thm16Fin
public import BipolarBusemann.Internal.Section4.Thm17Quad

/-!
# `thm_1_7_iv`: from `M_{0,∞}` to the quadrant map `M̂_{0,∞}` (packet B10b, S17.5)

Let `ζ̂ = Zhat (shiftSeq ξ 0)` and let `z = λ̂_{T_{j+1}}^- = b` be a cut vertex of the quadrant map.  If `X(k) = U(k)` is a
Busemann function of `{x_k}` and `x_0 → x_1` is an edge, then `U(1) - U(0) = XDP(1, z) - XDP(0, z)`, where the two distances
are computed in the quiver `HalfPlane ζ̂` of the quadrant map: the separation of `x_0, x_1` from all but finitely many
vertices by `z` (`path_avoiding_finite`, `t17_avoid_succ`) and the transfer of distances `hat_dist_half0` give
`eventually_diff_const`.  All distances name their carrier (ERRATA R6).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant Quiver

/-- The head `λ̂_0^+` of the root edge of `M̂_{0,∞}`, as a vertex of its quiver. -/
noncomputable def t17A1 (ξ : ℤ → Step) : QV ξ 0 :=
  ⟨endId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) 0 true, 0, true, rfl⟩

theorem t17_hatToHalf0_a1 {ξ : ℤ → Step} (c : HatCtx ξ 0) :
    (hatToHalf0 ξ 0 (t17A1 ξ)).1 = endId (shiftSeq ξ 0) 0 true := by
  have h1 := hatToHalf0_plane c.hL c.hR (t17A1 ξ)
  have h2 : hatPlaneVtx ξ ((0 : ℕ) : ℤ) (t17A1 ξ) = (Quot.mk (Glue ξ) (((0 : ℕ) : ℤ), true) : Vtx ξ) := by
    rw [hatPlaneVtx_eq c.hL c.hR (u := t17A1 ξ) (i := 0) (σ := true) rfl, jdict_zero]
    simp only [Nat.cast_zero, add_zero]
    rfl
  have h3 : (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f
      (⟨endId (shiftSeq ξ 0) 0 true, 0, true, rfl⟩ : UsedHP (shiftSeq ξ 0)) =
        (Quot.mk (Glue ξ) (((0 : ℕ) : ℤ), true) : Vtx ξ) := by
    show (halfToPlaneAt ξ 0).f (endId (shiftSeq ξ 0) 0 true) = _
    rw [(halfToPlaneAt ξ 0).f_endId]
    simp only [zero_add, Nat.cast_zero]
    rfl
  have := (halfToPlaneQEmb (halfToPlaneAt ξ 0)).inj (h1.trans (h2.trans h3.symm))
  exact congrArg Subtype.val this

theorem t17_endId_zero_true (ζ : ℕ → Step) : endId ζ 0 true = 1 := by
  simp [endId, stageN, KState.init, KState.edge, KState.active]

theorem t17_avoid_succ {V : Type*} [Quiver V] {x x' z : V} (e : x ⟶ x') (hz : z ≠ x) :
    AvoidSet x' z ⊆ AvoidSet x z := by
  rintro y ⟨p, hp⟩
  refine ⟨e.toPath.comp p, fun h => ?_⟩
  rw [Quiver.Path.vertices_comp] at h
  rcases List.mem_append.1 h with h | h
  · have : z ∈ e.toPath.vertices.dropLast := h
    simp [Quiver.Hom.toPath, Quiver.Path.vertices] at this
    exact hz this
  · exact hp h

theorem t17_root_edge (ξ : ℤ → Step) : Nonempty (hatRoot ξ 0 ⟶ t17A1 ξ) := by
  refine ⟨⟨lamId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) 0, ⟨0, rfl⟩, ?_, ?_⟩⟩
  · exact edgeEnd_lamId _ 0 false
  · exact edgeEnd_lamId _ 0 true

local notation "Zh" ξ => Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))

theorem t17_bridge {ξ : ℤ → Step} {n1 : ℕ} (c0 : HatCtx ξ 0) (c1 : HatCtx ξ n1) (X : XDPKind)
    (u : ℤ → HalfPlane (shiftSeq ξ 0)) (he : Nonempty (u 0 ⟶ u 1))
    (hu0 : hpNat (u 0) = endId (shiftSeq ξ 0) 0 false)
    (hu1 : hpNat (u 1) = endId (shiftSeq ξ 0) 0 true)
    (hu1' : hpNat (u 1) = endId (shiftSeq ξ 0) n1 false)
    {w : ℕ+ → HalfPlane (shiftSeq ξ 0)} (hw : Admissible Set.univ u w)
    (U : ℤ → ℤ)
    (hBus : IsBusemann (V := HalfPlane (shiftSeq ξ 0)) X Set.univ (Set.mem_univ 0) u (fun k => U k.1))
    {b j : ℕ} (hb : 1 ≤ b) (hcut : qbCutVtx (Zh ξ) j = hpOf (Zh ξ) b)
    (hr1 : Quiver.Reachable (hpOf (Zh ξ) 1) (hpOf (Zh ξ) b))
    (hd1 : XDPKind.dist (V := HalfPlane (Zh ξ)) X (hpOf (Zh ξ) 1) (hpOf (Zh ξ) b) =
      (((b - 1 : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    ∃ k : ℕ, XDPKind.dist (V := HalfPlane (Zh ξ)) X (hpOf (Zh ξ) 0) (hpOf (Zh ξ) b) =
        (((k : ℕ) : ℕ∞) : WithBot ℕ∞) ∧ U 1 = ((b - 1 : ℕ) : ℤ) - k := by
  obtain ⟨ee⟩ := he
  have hx0 : u 0 = hatSrc ξ 0 := hu0
  have hx1 : u 1 = hatSrc ξ n1 := hu1'
  have hx1' : u 1 = (hatToHalf0 ξ 0 (t17A1 ξ)).1 := hu1.trans (t17_hatToHalf0_a1 c0).symm
  -- reachability and the transferred distances
  obtain ⟨q⟩ := t17_root_edge ξ
  have ha1 : (hatPlaneVtx ξ ((0 : ℕ) : ℤ) (t17A1 ξ) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈
      hatReachSet ξ ((0 : ℕ) : ℤ) := hatReach_of_path c0 (Quiver.Path.nil.cons q) (hatRoot_mem c0)
  have hrootv : (hatRoot ξ 0).1 = hpOf (Zh ξ) 0 := endId_zero_false (Zh ξ)
  have hcutv : (hatCut ξ 0 j).1 = hpOf (Zh ξ) b := hcut
  have ha1v : (t17A1 ξ).1 = hpOf (Zh ξ) 1 := t17_endId_zero_true (Zh ξ)
  have D0 : XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 0) (hatCutVtx ξ 0 j) =
      XDPKind.dist (V := HalfPlane (Zh ξ)) X (hpOf (Zh ξ) 0) (hpOf (Zh ξ) b) := by
    have e1 := hat_dist_half0 c0.hL c0.hR c0.hlink c0.hO c0.hV c0.hA c0.h213 c0.hmin X (hatRoot ξ 0)
      (hatCut ξ 0 j) (hatRoot_mem c0)
    have u1 := (usedHPEmbHalf (Zh ξ)).dist X (hatRoot ξ 0) (hatCut ξ 0 j)
    have : u 0 = (hatToHalf0 ξ 0 (hatRoot ξ 0)).1 := by rw [hx0, hatSrc_eq_root c0]
    rw [this]
    refine e1.symm.trans ?_
    refine u1.symm.trans ?_
    rw [← hrootv, ← hcutv]
    rfl
  have D1 : XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 1) (hatCutVtx ξ 0 j) =
      XDPKind.dist (V := HalfPlane (Zh ξ)) X (hpOf (Zh ξ) 1) (hpOf (Zh ξ) b) := by
    have e1 := hat_dist_half0 c0.hL c0.hR c0.hlink c0.hO c0.hV c0.hA c0.h213 c0.hmin X (t17A1 ξ)
      (hatCut ξ 0 j) ha1
    have u1 := (usedHPEmbHalf (Zh ξ)).dist X (t17A1 ξ) (hatCut ξ 0 j)
    rw [hx1']
    refine e1.symm.trans ?_
    refine u1.symm.trans ?_
    rw [← ha1v, ← hcutv]
    rfl
  -- separation
  have hz0 : hatCutVtx ξ 0 j ≠ u 0 := by
    intro h
    have h1 : hatToHalf0 ξ 0 (hatCut ξ 0 j) = hatToHalf0 ξ 0 (hatRoot ξ 0) := by
      apply Subtype.ext
      have : (hatToHalf0 ξ 0 (hatRoot ξ 0)).1 = u 0 := by rw [hx0, hatSrc_eq_root c0]
      rw [this]
      exact h
    have h2 := hatToHalf0_inj c0.hL c0.hR h1
    have h3 := congrArg Subtype.val h2
    have : hpNat (hatCut ξ 0 j).1 = hpNat (hatRoot ξ 0).1 := h3
    rw [hcutv, hrootv] at this
    change b = 0 at this
    omega
  have hx : FinSep (u 0) (hatCutVtx ξ 0 j) := by
    rw [hx0]
    exact ⟨hatCutVtx_reach c0 j, path_avoiding_finite c0 j⟩
  have hx' : FinSep (u 1) (hatCutVtx ξ 0 j) := by
    refine ⟨?_, (hx.2.subset (t17_avoid_succ ee hz0))⟩
    obtain ⟨r⟩ := hr1
    have h1 : Nonempty (Quiver.Path (t17A1 ξ) (hatCut ξ 0 j)) := by
      refine ((usedHPEmbHalf (Zh ξ)).nonempty_path_iff (t17A1 ξ) (hatCut ξ 0 j)).1 ?_
      have e1 : (usedHPEmbHalf (Zh ξ)).f (t17A1 ξ) = hpOf (Zh ξ) 1 := ha1v
      have e2 : (usedHPEmbHalf (Zh ξ)).f (hatCut ξ 0 j) = hpOf (Zh ξ) b := hcutv
      rw [e1, e2]
      exact ⟨r⟩
    rw [hx1']
    exact reach_image_from_hat c0 ha1 h1
  have hf0 : ∀ y, Nonempty (Quiver.Path (u 0) y) → ∃ k : ℕ,
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 0) y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [hx0]
    exact fun y hy => dist_finite_hat c0 X hy
  have hf1 : ∀ y, Nonempty (Quiver.Path (u 1) y) → ∃ k : ℕ,
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 1) y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [hx1]
    exact fun y hy => dist_finite_hat c1 X hy
  obtain ⟨k0, hk0⟩ := hf0 _ hx.1
  have hD1 : XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 1) (hatCutVtx ξ 0 j) =
      (((b - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := D1.trans hd1
  have hev := eventually_diff_const X hk0 hD1 hx hx' hf0 hf1 hw.1 (hw.2 0 (Set.mem_univ 0))
    (hw.2 1 (Set.mem_univ 1))
  obtain ⟨j', ⟨m1, n1', hm1, hn1, hmn⟩, ⟨m2, n2, hm2, hn2, hBu⟩⟩ :=
    (hev.and (hBus.2 w hw ⟨0, Set.mem_univ 0⟩ ⟨1, Set.mem_univ 1⟩)).exists
  have e1 := (qb_fin_eq_some_iff (ζ := shiftSeq ξ 0) X).1 hm2
  have e2 := (qb_fin_eq_some_iff (ζ := shiftSeq ξ 0) X).1 hn2
  rw [hm1] at e1
  rw [hn1] at e2
  have e1' : m1 = m2 := by exact_mod_cast e1
  have e2' : n1' = n2 := by exact_mod_cast e2
  refine ⟨k0, D0.symm.trans hk0, ?_⟩
  have h0 := hBus.1
  change U 1 - U 0 = _ at hBu
  change U 0 = 0 at h0
  subst e1' e2'
  omega

end BipolarBusemann.Internal.Section4

end
