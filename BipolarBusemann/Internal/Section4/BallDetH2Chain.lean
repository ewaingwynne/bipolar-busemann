module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2Wrap
public import BipolarBusemann.Internal.Section4.BallDetH2Stab

/-!
# `h2`: the shared chain `β_n` inside the piece `C` (packet BALLDET-F, round 4)

A *shared edge* is the image `ι λ̂_i` of an edge of `M(ẑ)` that is an edge of `C = PrimeEdges ξ n` (an edge of
`β_n`: its left face is a face of `M̂'`).

* `shared_mem_beta`: a shared edge is an edge of `β_n` in `M_{n,∞}`.
* `beta_out_unique`: two shared edges with the same tail are equal (`β_n` follows the leftmost outgoing edge).
* `chain_C`: at a frozen vertex, the first return of the stage to `C` from the reverse dart of a shared edge is the
  forward dart of a shared edge (the next edge of `β_n`): the chain rule that identifies `β_n` inside `C` from its
  root.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc in
/-- a shared edge is an edge of `β_n` -/
theorem shared_mem_beta {i : ℕ}
    (h : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) ∈ PrimeEdges ξ n) :
    lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i) ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)) := by
  obtain ⟨f, hP, s, hs⟩ := h
  cases s with
  | true => exact absurd hP (hat_right_not_prime hc hs)
  | false =>
    rw [hatEdgeId_lam] at hs
    rcases left_face_hat_edge_dich hc hs (prime_not_old hP) with ⟨g, hg', rfl⟩ | ⟨-, hβ⟩
    · exact absurd hP (prime_not_hat hc hg')
    · exact hβ

theorem edgeEnd_lam_false (ζ : ℕ → Step) (a : ℕ) :
    edgeEnd ζ (lamId ζ a) false = some (endId ζ a false) := by
  rw [edgeEnd_tail_eq ζ (KState.lamId_lt ζ a), endId_false_eq']
  rfl

include hc in
/-- **Two shared edges with the same tail are equal.** -/
theorem beta_out_unique {i i' : ℕ}
    (h : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) ∈ PrimeEdges ξ n)
    (h' : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i') ∈ PrimeEdges ξ n)
    (ht : edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) false =
      edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i')) false) :
    hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) =
      hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i') := by
  obtain ⟨m, hm⟩ := shared_mem_beta hc h
  obtain ⟨m', hm'⟩ := shared_mem_beta hc h'
  rw [leftPathHalf_bedge hc.hL hc.hR] at hm hm'
  have hb := Option.some.inj hm
  have hb' := Option.some.inj hm'
  have t1 := (leftOutHalf_spec _ (bedge_leftOut hc.hL m)).2
  have t2 := (leftOutHalf_spec _ (bedge_leftOut hc.hL m')).2
  rw [hb, edgeEnd_lam_false] at t1
  rw [hb', edgeEnd_lam_false] at t2
  rw [hatEdgeId_lam, hatEdgeId_lam, edgeEnd_lam_false, edgeEnd_lam_false] at ht
  have h0 := (endId0_iff ξ n _ _ false false).1 (Option.some.inj ht)
  have hv : bvtx (shiftSeq ξ (n : ℤ)) m = bvtx (shiftSeq ξ (n : ℤ)) m' := by
    have := t1.symm.trans ((congrArg some h0).trans t2)
    exact Option.some.inj this
  have hbb : bedge (shiftSeq ξ (n : ℤ)) m = bedge (shiftSeq ξ (n : ℤ)) m' := by
    have e1 := bedge_leftOut hc.hL (ζ := shiftSeq ξ (n : ℤ)) m
    have e2 := bedge_leftOut hc.hL (ζ := shiftSeq ξ (n : ℤ)) m'
    rw [hv] at e1
    exact Option.some.inj (e1.symm.trans e2)
  rw [hb, hb'] at hbb
  rw [hatEdgeId_lam, hatEdgeId_lam, KState.lamId_inj _ hbb]

include hc hg hq in
/-- **The chain rule in `C`.** -/
theorem chain_C (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    {K k0 e : ℕ} (hK : k0 ≤ K) (hsS : 2 * e + 1 < 2 * (stageN (shiftSeq ξ 0) K).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) K).vt (2 * e + 1)))
    (hhat : ∃ i, e = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n) (2 * e + 1) y) :
    y % 2 = 0 ∧ (∃ i, y / 2 = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) ∧
      y / 2 ∈ PrimeEdges ξ n := by
  classical
  have hS := good_stageN (shiftSeq ξ 0) K
  have hfzK := p41_fz_stageN (shiftSeq ξ 0) hK hfz
  let D : Fin (2 * (stageN (shiftSeq ξ 0) K).E.length) := ⟨2 * e + 1, hsS⟩
  set σ := (kmapCM (stageN (shiftSeq ξ 0) K) hS).rot with hσ
  obtain ⟨Y, rfl, m, hm, rfl, hYC, hmin⟩ := (stageNext_iff_fret hS (PrimeEdges ξ n) D y).1 hy
  set u := (σ ^ m) D with hu
  have hvu : (stageN (shiftSeq ξ 0) K).vt u.1 = (stageN (shiftSeq ξ 0) K).vt (2 * e + 1) :=
    (Good.vt_sameCycle hS (x := D) (y := u) ⟨(m : ℤ), by rw [zpow_natCast]⟩).symm
  obtain ⟨i₀, hi₀⟩ := hhat
  have hact : IsActiveEdge (shiftSeq ξ 0) ((2 * e + 1) / 2) := by
    rw [show (2 * e + 1) / 2 = e by omega, hi₀, hatEdgeId_lam]; exact ⟨_, rfl⟩
  have hpres := frozen_active_present (shiftSeq ξ 0) hK hfz hsS rfl hact
  rw [show (2 * e + 1) / 2 = e by omega] at hpres
  -- the Prime face of a non-hat edge of `C`: both recorded faces are faces of `M̂'`
  have nonhat : ∀ e' : ℕ, e' ∈ PrimeEdges ξ n →
      (¬ ∃ i, e' = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) → ∀ (s : Bool) (G : ℕ),
      faceSideHalf (shiftSeq ξ 0) e' s = some G → PrimeFace ξ n G := by
    intro e' he'C hnh s G hGs
    have hnP : e' ∉ hatEdgeId ξ n '' Set.range q := by
      rintro ⟨p, ⟨i', rfl⟩, hpe⟩
      obtain ⟨i'', hi''⟩ := (hq.2.1 i').1
      exact hnh ⟨i'', by rw [hi'', hpe]⟩
    have hmem : e' ∈ SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true := by
      rw [hside]; exact Or.inl he'C
    rcases mem_sideEdgesHalf_true.1 hmem with h1 | ⟨f, hf, hfs⟩
    · exact absurd h1 hnP
    · rcases leftFaces_prime_or_hat hc hg hq hW hJ (leftFaces_of_edge hnP hf hfs hGs) with
        hP | ⟨fh, hfh, rfl⟩
      · exact hP
      · exfalso
        obtain ⟨e0, s0, hs0⟩ := leftFaces_side hfh
        obtain ⟨eh', ⟨i'', hi''⟩, hde, -⟩ := bdLeak_face_image hc hg hs0 hGs
        exact hnh ⟨i'', by rw [hi'', hde]⟩
  by_cases hu' : u.1 ^^^ 1 ∈ (stageN (shiftSeq ξ 0) K).outerCycle
  · rcases mem_outerCycle_iff.1 hu' with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exfalso
      have hua : u.1 = 2 * a + 1 := by
        have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_even] at this; exact this
      rw [hua, vt_bwd] at hvu
      exact hfzK.2 (Or.inl ⟨a, ha, Or.inr hvu⟩)
    · exfalso
      have hua : u.1 = 2 * a + 1 := by
        have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_even] at this; exact this
      rw [hua, vt_bwd] at hvu
      exact hfzK.2 (Or.inr (Or.inl ⟨a, ha, Or.inr hvu⟩))
    · have hua : u.1 = 2 * a := by
        have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_odd] at this; exact this
      have haC : a ∈ PrimeEdges ξ n := by
        have : u.1 / 2 = a := by omega
        rw [← this]; exact hYC
      obtain ⟨i, hi⟩ := hat_of_LR_prime hc hW ha haC
      have hdiv : u.1 / 2 = a := by omega
      exact ⟨by omega, ⟨i, by rw [hdiv, hi]⟩, hYC⟩
    · exfalso
      have hua : u.1 = 2 * a := by
        have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_odd] at this; exact this
      rw [hua, vt_fwd, vt_bwd] at hvu
      exact hS.inv.src_pres e (by omega) hpres (hvu ▸ (hS.inv.src_ll a ha).1)
  · obtain ⟨G, hG⟩ := faceId_of_not_outer (xor1_lt u.2) hu'
    have hGs := sliceFaceSide_of_stage_dart hG
    rw [xor1_div] at hGs
    obtain ⟨c', rfl⟩ : ∃ c', m = c' + 1 := ⟨m - 1, by omega⟩
    set w := (σ ^ c') D with hw
    have hwu : σ w = u := by rw [hu, hw, pow_succ', Equiv.Perm.mul_apply]
    have h1 := phi_xor_eq_rot_inv hS u
    have e1 : (kmapCM (stageN (shiftSeq ξ 0) K) hS).rot⁻¹ u = w := by
      rw [← hwu]; simp [hσ]
    rw [e1] at h1
    have hscφ : (phiOf hS).SameCycle ⟨u.1 ^^^ 1, xor1_lt u.2⟩ w := ⟨1, by simpa using h1⟩
    have hwo : w.1 ∉ (stageN (shiftSeq ξ 0) K).outerCycle := fun hh =>
      hu' (CycPart.mem_of_sameCycle hS.perm (outerCycle_mem_cycles _) hh hscφ.symm)
    have hfw := faceId_rot_xor w hwo
    rw [show (kmapCM (stageN (shiftSeq ξ 0) K) (good_stageN (shiftSeq ξ 0) K)).rot w = u from hwu, hG] at hfw
    have hws := sliceFaceSide_of_stage_dart hfw.symm
    have hGnP : ¬ PrimeFace ξ n G := by
      intro hGP
      rcases Nat.eq_zero_or_pos c' with h0 | hpos
      · have hwD : w = D := by rw [hw, h0]; simp
        rw [hwD] at hws
        have e2 : D.1 / 2 = e := by show (2 * e + 1) / 2 = e; omega
        have e3 : decide (D.1 % 2 = 1) = true := by
          have : D.1 % 2 = 1 := by show (2 * e + 1) % 2 = 1; omega
          simp [this]
        rw [e2, e3, hi₀] at hws
        exact hat_right_not_prime hc hws hGP
      · exact hmin c' hpos (by omega) ⟨G, hGP, _, hws⟩
    rcases Nat.even_or_odd' u.1 with ⟨e', he' | he'⟩
    · have hdiv : u.1 / 2 = e' := by omega
      have hdec : decide ((u.1 ^^^ 1) % 2 = 1) = true := by rw [he', xor1_even]; simp
      rw [hdiv, hdec] at hGs
      have he'C : e' ∈ PrimeEdges ξ n := hdiv ▸ hYC
      have hhat' : ∃ i, e' = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) := by
        by_contra hnh
        exact hGnP (nonhat e' he'C hnh true G hGs)
      obtain ⟨i, hi⟩ := hhat'
      exact ⟨by omega, ⟨i, by rw [hdiv, hi]⟩, hYC⟩
    · exfalso
      have hdiv : u.1 / 2 = e' := by omega
      have hdec : decide ((u.1 ^^^ 1) % 2 = 1) = false := by rw [he', xor1_odd]; simp
      rw [hdiv, hdec] at hGs
      have he'C : e' ∈ PrimeEdges ξ n := hdiv ▸ hYC
      by_cases hhat' : ∃ i, e' = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)
      · obtain ⟨i, hi⟩ := hhat'
        obtain ⟨f, hP, s, hs⟩ := he'C
        cases s with
        | true => rw [hi] at hs; exact hat_right_not_prime hc hs hP
        | false => rw [hGs] at hs; exact hGnP (Option.some.inj hs ▸ hP)
      · exact hGnP (nonhat e' he'C hhat' false G hGs)

end BipolarBusemann.Internal.Section4

end
