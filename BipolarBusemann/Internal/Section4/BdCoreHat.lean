module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdCoreDict
public import BipolarBusemann.Internal.Section4.CompareMain
public import BipolarBusemann.Internal.Transport.MirrorVtxBeta

/-!
# N2 and Core, left selector (packet BD-CORE)

`leftOut_hat_prime`: at a reachable vertex of `M(ẑ)` (`ẑ = Zhat (shiftSeq ξ n)`) the quadrant selector
`leftOutHalf ẑ` is `λ̂_j`, and the selector of `M_{n,∞}` at the corresponding vertex is `λ_{jdict j}`.
`leftOut_hat_half` composes this with N1 at shifts `n` and `0`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant Relation
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

variable {ξ : ℤ → Step} {n : ℕ}

theorem bd_nS_surj {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (N : ℕ) : ∃ k, nS ζ k = N := by
  classical
  have hex : ∃ k, N ≤ nS ζ k := nS_unbounded hL hR N
  set k := Nat.find hex with hk
  have hk1 : N ≤ nS ζ k := Nat.find_spec hex
  refine ⟨k, le_antisymm ?_ hk1⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0, nS_zero]; exact Nat.zero_le _
  · have hlt : ¬ N ≤ nS ζ (k - 1) := Nat.find_min hex (by omega)
    have := nS_step ζ (k - 1)
    rw [Nat.sub_add_cancel hpos] at this
    omega

/-- The plane time of the leftmost out-edge at a reachable vertex of `M̂_{n,∞}` is at least `n`. -/
theorem bd_plane_left_ge (hc : CmpCtx ξ n) {i : ℕ} {σ : Bool} {t : ℤ}
    (hr : HatReach ξ n (usedEnd ξ n i σ))
    (hp : leftOutPlane ξ ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) σ = some t) : (n : ℤ) ≤ t := by
  by_contra hlt
  push Not at hlt
  have hv := leftOutPlane_vtx hp
  have e2 := hatPlaneVtx_eq hc.hL hc.hR (u := usedEnd ξ n i σ) (i := i) (σ := σ) rfl
  have hr' : ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false))
      (Quot.mk (Glue ξ) ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ), σ)) := by
    have h' : ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false) : Vtx ξ)
        (hatPlaneVtx ξ (n : ℤ) (usedEnd ξ n i σ) : Vtx ξ) := hr
    rw [e2] at h'
    exact h'
  have hw := hat_reach_no_past hc.hO hc.hV hc.hA hc.h213 hlt hv hr'
  have hroot : leftOutPlane ξ (n : ℤ) false = some t := by
    have hg : Glue ξ ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ), σ) ((n : ℤ), false) :=
      (MirrorPlaneIso.quot_eq_iff_glue ξ _ _).1 hw
    rw [← leftOutPlane_glue ξ hg]; exact hp
  have := betaV_ge hc.hO hc.hV hc.hA hc.h213 0 t (by rw [betaV_zero]; exact hroot)
  omega

/-- Closure of the hat vertices under out-edges: a plane out-edge `λ_t` of a hat vertex is a hat edge. -/
theorem bd_hat_edge_at (hc : CmpCtx ξ n) {i : ℕ} {σ : Bool} (hr : HatReach ξ n (usedEnd ξ n i σ))
    {t : ℕ} (hv : endId (shiftSeq ξ 0) t false =
      endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i) σ) :
    ∃ j, t = n + jdict (shiftSeq ξ (n : ℤ)) j := by
  have hu : HatVtx ξ n (endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i) σ) :=
    ⟨usedEnd ξ n i σ, hr, hatToHalf0_endId hc (usedEnd ξ n i σ) i σ rfl⟩
  obtain ⟨-, j, hj⟩ := hatVtx_step hc hu (e := lamId (shiftSeq ξ 0) t) ⟨t, rfl⟩
    (by rw [edgeEnd_lamId]; exact congrArg some hv) (by rw [edgeEnd_lamId])
  exact ⟨j, KState.lamId_inj _ hj⟩

/-- The plane data at a reachable vertex: the plane leftmost out-edge is a hat edge. -/
theorem bd_left_plane_data (hc : CmpCtx ξ n) {i : ℕ} {σ : Bool}
    (hr : HatReach ξ n (usedEnd ξ n i σ)) :
    ∃ (t : ℤ) (j : ℕ), leftOutPlane ξ ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) σ = some t ∧
      (n : ℤ) ≤ t ∧ t = (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ) := by
  obtain ⟨t, hp⟩ := leftOutPlane_isSome hc.hV ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) σ
  have hnt := bd_plane_left_ge hc hr hp
  have hv := leftOutPlane_vtx hp
  have hv' : endId (shiftSeq ξ 0) t.toNat false =
      endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i) σ := by
    rw [endId_eq_iff_glue]
    have hg := (MirrorPlaneIso.quot_eq_iff_glue ξ _ _).1 hv
    have h1 : (0 : ℤ) + (t.toNat : ℤ) = t := by omega
    have h2 : (0 : ℤ) + ((n + jdict (shiftSeq ξ (n : ℤ)) i : ℕ) : ℤ) =
        (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ) := by push_cast; ring
    rw [h1, h2]; exact hg
  obtain ⟨j, hj⟩ := bd_hat_edge_at hc hr hv'
  exact ⟨t, j, hp, hnt, by omega⟩

/-- **N2, left.** -/
theorem leftOut_hat_prime (hc : CmpCtx ξ n) {i : ℕ} {σ : Bool}
    (hr : HatReach ξ n (usedEnd ξ n i σ))
    (_ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ)) :
    ∃ j, leftOutHalf (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ) =
        some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
      leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i) σ) =
        some (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) j)) := by
  set ζ' := shiftSeq ξ (n : ℤ) with hζ'
  obtain ⟨t, hp⟩ := leftOutPlane_isSome hc.hV ((n : ℤ) + (jdict ζ' i : ℕ)) σ
  have hnt := bd_plane_left_ge hc hr hp
  -- the plane edge is a hat edge
  have hv := leftOutPlane_vtx hp
  have hv' : endId (shiftSeq ξ 0) t.toNat false =
      endId (shiftSeq ξ 0) (n + jdict ζ' i) σ := by
    rw [endId_eq_iff_glue]
    have hg := (MirrorPlaneIso.quot_eq_iff_glue ξ _ _).1 hv
    have h1 : (0 : ℤ) + (t.toNat : ℤ) = t := by omega
    have h2 : (0 : ℤ) + ((n + jdict ζ' i : ℕ) : ℤ) = (n : ℤ) + (jdict ζ' i : ℕ) := by push_cast; ring
    rw [h1, h2]; exact hg
  obtain ⟨j, hj⟩ := bd_hat_edge_at hc hr hv'
  rw [← hζ'] at hj
  have htj : (t - n).toNat = jdict ζ' j := by omega
  obtain ⟨K0, hK0⟩ := bd_leftOut_stage hc.hV hp hnt
  refine ⟨j, ?_, ?_⟩
  · -- the quadrant selector
    have hL : ∀ c : ℤ, ∃ n', Lw1 ζ' n' ≤ c := hc.hL
    have hR : ∀ c : ℤ, ∃ n', Rw2 ζ' n' ≤ c := hc.hR
    obtain ⟨k2, hk2⟩ := nS_unbounded hL hR (max i j)
    set k0 := max (max K0 (jdict ζ' i)) k2 with hk0def
    have hK0k0 : K0 ≤ k0 := le_trans (le_max_left _ _) (le_max_left _ _)
    have hjik0 : jdict ζ' i ≤ k0 := le_trans (le_max_right _ _) (le_max_left _ _)
    have hnS0 : max i j ≤ nS ζ' k0 := le_trans hk2 (nS_mono ζ' (le_max_right _ _))
    unfold leftOutHalf
    apply BipolarBusemann.Internal.Quadrant.evLim_eq_some
    rw [Filter.eventually_atTop]
    refine ⟨nS ζ' k0 + 1, fun N hN => ?_⟩
    obtain ⟨k, hk⟩ := bd_nS_surj hL hR N
    subst hk
    have hkk : k0 < k := by
      by_contra hcon
      have := nS_mono ζ' (not_lt.1 hcon)
      omega
    obtain ⟨ι, ν, hd, hC⟩ := canonQ_all hL hR k
    have hi : i ≤ nS ζ' k := by omega
    have hjk : j ≤ nS ζ' k := by omega
    have hjik : jdict ζ' i ≤ k := by omega
    have hKk : K0 ≤ k := by omega
    have hvlt := canon_endId_lt (ζ := ζ') (nS ζ' k) i hi σ
    have hνv := canon_endId hd hC hi hjik σ
    have hleft : (stageN ζ' k).leftOut (ν (endId (Zhat ζ') i σ)) = some (lamId ζ' (jdict ζ' j)) := by
      rw [← hνv, ← htj]; exact hK0 k hKk
    have hcl : ∀ x, x < 2 * (stageN ζ' k).E.length → (stageN ζ' k).vt x = ν (endId (Zhat ζ') i σ) →
        (stageN ζ' k).presentFwd x = true → x / 2 ∈ {e | S1c ζ' e} := by
      intro x hx hvx hpx
      obtain ⟨hev, hpr⟩ := (presentFwd_iff hx).1 hpx
      obtain ⟨i', hi', hlam⟩ := present_is_lam ζ' k (x / 2) (by omega) hpr
      have hvx' : (stageN ζ' k).vt x = ((stageN ζ' k).edge (x / 2)).tail := by
        unfold KState.vt; rw [if_pos hev]
      have h1 : endId ζ' i' false = endId ζ' (jdict ζ' i) σ := by
        rw [endId_eq_edge_ends ζ' hi' false, hlam]
        simp only [Bool.false_eq_true, ite_false]
        rw [← hvx', hvx, ← hνv]
      have h2 := (endId0_iff ξ n i' (jdict ζ' i) false σ).2 h1
      obtain ⟨j', hj'⟩ := bd_hat_edge_at hc hr (t := n + i') h2
      rw [← hζ'] at hj'
      have hij' : i' = jdict ζ' j' := by omega
      show S1c ζ' (x / 2)
      rw [← hlam, hij']
      exact canon_lam_S1c hL hR j'
    obtain ⟨ê, hê, hιê, hsel⟩ := bd_dict_leftOut (KState.good_stageN ζ' k)
      (KState.good_stageN _ _) hd hvlt hcl hleft
    have hlam := hC j hjk
    have hlamlt : lamId (Zhat ζ') j < (stageN (Zhat ζ') (nS ζ' k)).E.length :=
      lt_of_lt_of_le (KState.lamId_lt _ j) (KState.stageN_E_mono _ hjk)
    have hê' : ê = lamId (Zhat ζ') j := hd.inj _ _ hê hlamlt (by rw [hιê, hlam])
    rw [hê'] at hsel
    exact hsel
  · have := leftOut_half_plane_nodef hc.hO hc.hV hp hnt
    rw [htj] at this
    exact this

/-- **Core, left.** -/
theorem leftOut_hat_half (hc : CmpCtx ξ n) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))))
    (ha : HatReach ξ n a) (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    ∃ e, leftOutHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1 = some e ∧
      leftOutHalf (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 = some (hatEdgeId ξ n e) := by
  obtain ⟨i, σ, hiσ⟩ := a.2
  have hae : a = usedEnd ξ n i σ := Subtype.ext hiσ.symm
  subst hae
  obtain ⟨j, h1, h2⟩ := leftOut_hat_prime hc ha ht
  refine ⟨lamId (Zhat (shiftSeq ξ (n : ℤ))) j, h1, ?_⟩
  obtain ⟨t, j', hp, hnt, htj⟩ := bd_left_plane_data hc ha
  have hN1 := leftOut_half_plane_nodef hc.hO hc.hV hp hnt
  rw [h2] at hN1
  have hjj : jdict (shiftSeq ξ (n : ℤ)) j = (t - n).toNat := KState.lamId_inj _ (Option.some.inj hN1)
  rw [hatToHalf0_endId hc (usedEnd ξ n i σ) i σ rfl, hatEdgeId_lam]
  have hp0 : leftOutPlane ξ ((0 : ℤ) + ((n + jdict (shiftSeq ξ (n : ℤ)) i : ℕ) : ℤ)) σ = some t := by
    have : (0 : ℤ) + ((n + jdict (shiftSeq ξ (n : ℤ)) i : ℕ) : ℤ) =
        (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ) := by push_cast; ring
    rw [this]; exact hp
  have hN0 := leftOut_half_plane_nodef hc.hO hc.hV hp0 (by omega)
  rw [hN0]
  congr 2
  omega


end BipolarBusemann.Internal.Section4

end
