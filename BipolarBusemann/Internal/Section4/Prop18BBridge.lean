module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17Bridge

/-!
# `prop_1_8_iv`: from `M_{0,∞}` to the quadrant map along `y_0 → y_1` (packet B12b)

`p18b_dist_finite_succ`: finiteness of distances passes along an edge.  `p18b_bridge` is the analogue of `t17_bridge`
for the family `y_k` (`K = Ici 0`) and an arbitrary hat vertex `a1` representing `y_1` (so `u 1 = hatToHalf0 a1`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant Quiver

theorem p18b_dist_finite_succ {V : Type*} [Quiver V] (X : XDPKind) {x x' : V} (e : x ⟶ x')
    (hf : ∀ y, Nonempty (Quiver.Path x y) → ∃ k : ℕ,
      XDPKind.dist (V := V) X x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    ∀ y, Nonempty (Quiver.Path x' y) → ∃ k : ℕ,
      XDPKind.dist (V := V) X x' y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  intro y ⟨p⟩
  obtain ⟨k, hk⟩ := hf y ⟨e.toPath.comp p⟩
  cases X with
  | ldp =>
    have hk' : DirectedDistances.ldp x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := hk
    show ∃ k : ℕ, DirectedDistances.ldp x' y = _
    rcases DirectedDistances.ldp_trichotomy x' y with ⟨h, -⟩ | ⟨-, -, q, hq, -⟩ | ⟨hu, -⟩
    · exact absurd ⟨p⟩ h
    · exact ⟨q.length, hq⟩
    · exfalso
      obtain ⟨q, hq⟩ := hu k
      have := DirectedDistances.length_le_ldp (e.toPath.comp q)
      rw [hk', Quiver.Path.length_comp] at this
      simp only [Quiver.Hom.toPath, Quiver.Path.length_cons, Quiver.Path.length_nil] at this
      have h2 : 0 + 1 + q.length ≤ k := by exact_mod_cast this
      omega
  | sdp =>
    obtain ⟨q, hq⟩ := DirectedDistances.exists_length_eq_sdp (⟨p⟩ : Quiver.Reachable x' y)
    exact ⟨q.length, by
      show ((DirectedDistances.sdp x' y : ℕ∞) : WithBot ℕ∞) = _
      rw [← hq]⟩

local notation "Zh" ξ => Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))

theorem p18b_bridge {ξ : ℤ → Step} (c0 : HatCtx ξ 0) (X : XDPKind)
    (u : ℤ → HalfPlane (shiftSeq ξ 0)) (he : Nonempty (u 0 ⟶ u 1))
    (hu0 : hpNat (u 0) = endId (shiftSeq ξ 0) 0 false) (a1 : QV ξ 0)
    (ha1 : (hatPlaneVtx ξ ((0 : ℕ) : ℤ) a1 : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ ((0 : ℕ) : ℤ))
    (hu1 : u 1 = (hatToHalf0 ξ 0 a1).1)
    {w : ℕ+ → HalfPlane (shiftSeq ξ 0)} (hw : Admissible (Set.Ici (0 : ℤ)) u w)
    (U : ℕ → ℤ)
    (hBus : IsBusemann (V := HalfPlane (shiftSeq ξ 0)) X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) u
      (fun k => U k.1.toNat))
    {b j n : ℕ} (hb : 1 ≤ b) (hcut : qbCutVtx (Zh ξ) j = hpOf (Zh ξ) b)
    (hr1 : Quiver.Reachable a1.1 (hpOf (Zh ξ) b))
    (hd1 : XDPKind.dist (V := HalfPlane (Zh ξ)) X a1.1 (hpOf (Zh ξ) b) = (((n : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    ∃ k : ℕ, XDPKind.dist (V := HalfPlane (Zh ξ)) X (hpOf (Zh ξ) 0) (hpOf (Zh ξ) b) =
        (((k : ℕ) : ℕ∞) : WithBot ℕ∞) ∧ U 1 = (n : ℤ) - k := by
  obtain ⟨ee⟩ := he
  have hx0 : u 0 = hatSrc ξ 0 := hu0
  have hrootv : (hatRoot ξ 0).1 = hpOf (Zh ξ) 0 := endId_zero_false (Zh ξ)
  have hcutv : (hatCut ξ 0 j).1 = hpOf (Zh ξ) b := hcut
  have D0 : XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 0) (hatCutVtx ξ 0 j) =
      XDPKind.dist (V := HalfPlane (Zh ξ)) X (hpOf (Zh ξ) 0) (hpOf (Zh ξ) b) := by
    have e1 := hat_dist_half0 c0.hL c0.hR c0.hlink c0.hO c0.hV c0.hA c0.h213 c0.hmin X (hatRoot ξ 0)
      (hatCut ξ 0 j) (hatRoot_mem c0)
    have u1 := (usedHPEmbHalf (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))).dist X (hatRoot ξ 0) (hatCut ξ 0 j)
    have : u 0 = (hatToHalf0 ξ 0 (hatRoot ξ 0)).1 := by rw [hx0, hatSrc_eq_root c0]
    rw [this]
    refine e1.symm.trans ?_
    refine u1.symm.trans ?_
    rw [← hrootv, ← hcutv]
    rfl
  have D1 : XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 1) (hatCutVtx ξ 0 j) =
      XDPKind.dist (V := HalfPlane (Zh ξ)) X a1.1 (hpOf (Zh ξ) b) := by
    have e1 := hat_dist_half0 c0.hL c0.hR c0.hlink c0.hO c0.hV c0.hA c0.h213 c0.hmin X a1
      (hatCut ξ 0 j) ha1
    have u1 := (usedHPEmbHalf (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))).dist X a1 (hatCut ξ 0 j)
    rw [hu1]
    refine e1.symm.trans ?_
    refine u1.symm.trans ?_
    rw [← hcutv]
    rfl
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
    have h1 : Nonempty (Quiver.Path a1 (hatCut ξ 0 j)) := by
      refine ((usedHPEmbHalf (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))).nonempty_path_iff a1 (hatCut ξ 0 j)).1 ?_
      have e2 : (usedHPEmbHalf (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))).f (hatCut ξ 0 j) = hpOf (Zh ξ) b := hcutv
      rw [e2]
      exact ⟨r⟩
    rw [hu1]
    exact reach_image_from_hat c0 ha1 h1
  have hf0 : ∀ y, Nonempty (Quiver.Path (u 0) y) → ∃ k : ℕ,
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 0) y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [hx0]
    exact fun y hy => dist_finite_hat c0 X hy
  have hf1 := p18b_dist_finite_succ X ee hf0
  obtain ⟨k0, hk0⟩ := hf0 _ hx.1
  have hD1 : XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 1) (hatCutVtx ξ 0 j) =
      (((n : ℕ) : ℕ∞) : WithBot ℕ∞) := D1.trans hd1
  have hev := eventually_diff_const X hk0 hD1 hx hx' hf0 hf1 hw.1 (hw.2 0 (Set.mem_Ici.2 le_rfl))
    (hw.2 1 (Set.mem_Ici.2 zero_le_one))
  obtain ⟨j', ⟨m1, n1', hm1, hn1, hmn⟩, ⟨m2, n2, hm2, hn2, hBu⟩⟩ :=
    (hev.and (hBus.2 w hw ⟨0, Set.mem_Ici.2 le_rfl⟩ ⟨1, Set.mem_Ici.2 zero_le_one⟩)).exists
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
