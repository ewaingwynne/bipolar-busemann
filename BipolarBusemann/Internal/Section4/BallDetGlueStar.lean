module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueLate
public import BipolarBusemann.Internal.Section4.SliceOuterCollar
public import BipolarBusemann.Internal.Section4.RigidHdetSetRight

/-!
# `BallDet`, clause 3: the first return of the piece from its root (packet BALLDET-F)

`star_next`: let `P` be an infinite geodesic of `M(ζ)` from the tail `x` of the old active edge `λ_n`
(`T = stageN ζ n`), without a face on both sides (J1), and let `D` be a piece consisting, away from the old edges,
of the edges of the closed right side of `P`, whose old edges are `λ_n` and the stubs of `T`.  In a later stage `S`
in which `x` is frozen, the first return of the rotation of `S` to `D` from the root dart `2 * P 0` is the forward
dart of `λ_n`.

Proof: backwards along the rotation at `x` from a dart `u` of `D` strictly between the root and `λ_n`.  The face on
the right of `u` is recorded (`x` is frozen, a new lower-right edge cannot start at `x`) and is a right face of `P`;
it is the face on the left of the previous dart, which is therefore again a new dart of the closed right side; at
the root dart the face on the left of `P 0` would be a right face of `P`, contradicting J1.

This identifies the lower-right boundary of the quadrant inside the piece (the hypothesis `h0` of
`restrPartIso_glue_chain`): the outer-face walk of the piece, backwards from the root.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

variable {ζ : ℕ → Step}

/-- A new edge of the lower-right boundary is created by an east step at the head of the active edge. -/
theorem newLR_tail (n : ℕ) : ∀ m, n ≤ m → ∀ a ∈ (stageN ζ m).LR, (stageN ζ n).E.length ≤ a →
    ∃ t, n ≤ t ∧ t < m ∧ a < (stageN ζ (t + 1)).E.length ∧
      ((stageN ζ (t + 1)).edge a).tail = ((stageN ζ t).edge (stageN ζ t).active).head := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro a ha hna
    have := (good_stageN ζ n).inv.wf.lt a (by simp [ha])
    omega
  | succ m hm ih =>
    intro a ha hna
    rcases LR_step_cases ζ m with h | ⟨h, hz, hUR, -⟩
    · rw [h] at ha
      obtain ⟨t, h1, h2, h3⟩ := ih a ha hna
      exact ⟨t, h1, by omega, h3⟩
    · rw [h] at ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨t, h1, h2, h3⟩ := ih a ha hna
        exact ⟨t, h1, by omega, h3⟩
      · have haa : a = lamId ζ (m + 1) := by simpa using ha
        have hstep : (stageN ζ m).step Step.east = (stageN ζ m).stepEast := rfl
        have hlam : lamId ζ (m + 1) = (stageN ζ m).E.length := by
          rw [lamId_succ, hz, hstep]; exact active_stepEast_nil hUR
        have hE : (stageN ζ (m + 1)).E = (stageN ζ m).E ++
            [⟨((stageN ζ m).edge (stageN ζ m).active).head, (stageN ζ m).nv, false⟩] := by
          rw [stageN_succ413, hz, hstep, (stepEast_nil_fields _ hUR).1]
        refine ⟨m, hm, by omega, ?_, ?_⟩
        · rw [haa, hlam, hE]; simp
        · rw [haa, hlam, edge_def, hE]
          simp

/-- A new lower-right edge does not start at the tail of an old present edge. -/
theorem newLR_not_old_tail {n m a e₀ : ℕ} (hm : n ≤ m) (ha : a ∈ (stageN ζ m).LR)
    (hna : (stageN ζ n).E.length ≤ a) (he₀ : e₀ < (stageN ζ n).E.length)
    (hp : ((stageN ζ n).edge e₀).missing = false)
    (ht : ((stageN ζ m).edge a).tail = ((stageN ζ n).edge e₀).tail) : False := by
  obtain ⟨t, h1, h2, h3, h4⟩ := newLR_tail n m hm a ha hna
  have he₀t : e₀ < (stageN ζ t).E.length := lt_of_lt_of_le he₀ (stageN_E_mono ζ h1)
  have hpt := stageN_present ζ h1 he₀ hp
  have hnot := (good_stageN ζ t).inv.snk_pres e₀ he₀t hpt
  apply hnot
  rw [(stageN_edge_ends ζ h1 he₀).1, ← ht, (stageN_edge_ends ζ (show t + 1 ≤ m by omega) h3).1, h4]
  exact List.mem_cons_self

/-- **The first return of the piece from its root is the old active edge.** -/
theorem star_next {n j k0 : ℕ} {X : XDPKind} {x : ℕ} {P : ℕ → ℕ} {D : Set ℕ}
    (hP : IsInfGeodesic X ζ x P)
    (hJ : ∀ f, f ∈ RightFacesHalf ζ (Set.range P) → f ∈ LeftFacesHalf ζ (Set.range P) → False)
    (hx : ((stageN ζ n).edge (stageN ζ n).active).tail = x)
    (hD1 : D ⊆ SideEdgesHalf ζ (Set.range P) false)
    (hD2 : ∀ e, e ∈ SideEdgesHalf ζ (Set.range P) false → (stageN ζ n).E.length ≤ e → e ∈ D)
    (hDact : ∀ e ∈ D, IsActiveEdge ζ e)
    (hSh : ∀ e, e < (stageN ζ n).E.length → (e ∈ D ↔ e ∈ (stageN ζ n).active :: (stageN ζ n).UR))
    (hk0 : p41Fz (stageN ζ k0) x) (hK : k0 ≤ n + j)
    (hP0S : P 0 < (stageN ζ (n + j)).E.length) :
    StageNext (stageN ζ (n + j)) D (2 * P 0) (2 * (stageN ζ n).active) := by
  classical
  have hT := good_stageN ζ n
  have hS := good_stageN ζ (n + j)
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  have hSS := sameStart_stageN ζ n j
  have hGS := glueSys_stage ζ n j
  have hfz : p41Fz (stageN ζ (n + j)) x := p41_fz_stageN ζ hK hk0
  have hactL : (stageN ζ n).active ∈ (stageN ζ n).active :: (stageN ζ n).UR := List.mem_cons_self
  have hal := mem_L_lt hT hactL
  have hatop : IsTop (stageN ζ n) (2 * (stageN ζ n).active) := Or.inl ⟨_, hT.inv.wf.active_mem, rfl⟩
  let dS : Fin (2 * (stageN ζ (n + j)).E.length) := ⟨2 * (stageN ζ n).active, by omega⟩
  let ρS : Fin (2 * (stageN ζ (n + j)).E.length) := ⟨2 * P 0, by omega⟩
  set σ := (kmapCM (stageN ζ (n + j)) hS).rot with hσ
  have hvd : (stageN ζ (n + j)).vt dS.1 = x := by
    show (stageN ζ (n + j)).vt (2 * (stageN ζ n).active) = x
    rw [hSS.vt_eq hal, vt_fwd, hx]
  have hvρ : (stageN ζ (n + j)).vt ρS.1 = x := vt_root_of_edgeEnd hP.1 hP0S
  have hsc : σ.SameCycle dS ρS := (Good.vt_eq_iff hS).1 (hvd.trans hvρ.symm)
  obtain ⟨L, hL0, hLd, hLmin⟩ := GlueSys.exists_period σ dS
  have hmod : ∀ t, (σ ^ t) dS = (σ ^ (t % L)) dS := fun t => perm_pow_mod σ hLd t
  obtain ⟨p, hp⟩ := hsc.exists_nat_pow_eq
  set p₀ := p % L with hp₀
  have hp₀L : p₀ < L := Nat.mod_lt _ hL0
  have hρ : (σ ^ p₀) dS = ρS := by rw [← hmod]; exact hp
  have hvu : ∀ c, (stageN ζ (n + j)).vt ((σ ^ c) dS).1 = x := fun c => by
    rw [← hvd]
    exact (Good.vt_sameCycle hS (x := dS) (y := (σ ^ c) dS) ⟨(c : ℤ), by rw [zpow_natCast]⟩).symm
  have hne : ∀ c c', c < c' → c' < L → (σ ^ c) dS ≠ (σ ^ c') dS := by
    intro c c' hcc hc' heq
    have h1 : (σ ^ (c' - c)) dS = dS := by
      have : (σ ^ c) ((σ ^ (c' - c)) dS) = (σ ^ c) dS := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show c + (c' - c) = c' by omega, heq]
      exact (σ ^ c).injective this
    exact hLmin (c' - c) (by omega) (by omega) h1
  -- the main claim
  have main : ∀ c, p₀ < c → c < L → ((σ ^ c) dS).1 / 2 ∈ D → False := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hpc hcL huD
      set u := (σ ^ c) dS with hu
      have hul := u.2
      by_cases hold : u.1 < 2 * (stageN ζ n).E.length
      · -- an old dart of the piece at `x` is the forward dart of the active edge
        have heL := (hSh _ (by omega)).1 huD
        have hvT : (stageN ζ n).vt u.1 = x := by rw [← hSS.vt_eq hold]; exact hvu c
        rcases Nat.even_or_odd' u.1 with ⟨e, he | he⟩
        · rw [he] at hvT heL
          rw [show 2 * e / 2 = e by omega] at heL
          rw [vt_fwd, ← hx] at hvT
          have hmem : e ∈ (stageN ζ n).UL ++ (stageN ζ n).UR := by
            rcases List.mem_cons.1 heL with h | h
            · rw [h]; exact List.mem_append_left _ hT.inv.wf.active_mem
            · exact List.mem_append_right _ h
          have hea := outer_fwd_uniq hT hmem (List.mem_append_left _ hT.inv.wf.active_mem) hvT
          have : u = dS := Fin.ext (by rw [he, hea])
          have h0 : (σ ^ 0) dS = (σ ^ c) dS := by simpa using this.symm
          exact hne 0 c (by omega) hcL h0
        · rw [he] at hvT heL
          rw [show (2 * e + 1) / 2 = e by omega] at heL
          rw [vt_bwd] at hvT
          have hpres := hT.inv.wf.ul _ hT.inv.wf.active_mem
          apply hT.inv.snk_pres _ (by omega) hpres
          rw [hx, ← hvT, urV_eq_map]
          exact List.mem_map_of_mem heL
      · -- a new dart
        have hnew : 2 * (stageN ζ n).E.length ≤ u.1 := not_lt.1 hold
        set e := u.1 / 2 with he
        have heS : e < (stageN ζ (n + j)).E.length := by omega
        have hnP : e ∉ Set.range P := by
          rintro ⟨i, hi⟩
          rcases Nat.even_or_odd' u.1 with ⟨e', he' | he'⟩
          · have hee : e = e' := by omega
            have h1 := edgeEnd_tail_eq ζ heS
            have h2 := hvu c
            rw [← hu, he', vt_fwd, ← hee] at h2
            rw [h2, ← hi] at h1
            have hi0 : i = 0 := isInfGeodesic_tail_injective hP (h1.trans hP.1.symm)
            have : u = ρS := Fin.ext (by
              show u.1 = 2 * P 0
              rw [he', ← hee, ← hi, hi0])
            rw [← hρ] at this
            exact hne p₀ c hpc hcL this.symm
          · have hee : e = e' := by omega
            have h1 := edgeEnd_head_eq ζ heS
            have h2 := hvu c
            rw [← hu, he', vt_bwd, ← hee] at h2
            rw [h2, ← hi, (hP.2.1 i).2] at h1
            have := isInfGeodesic_tail_injective hP (h1.trans hP.1.symm)
            omega
        -- the reverse of `u` is not on the outer cycle
        have hu' : u.1 ^^^ 1 ∉ (stageN ζ (n + j)).outerCycle := by
          intro hout
          rcases mem_outerCycle_iff.1 hout with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
          · have hua : u.1 = 2 * a + 1 := by
              have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_even] at this; exact this
            have h2 := hvu c
            rw [← hu, hua, vt_bwd] at h2
            exact hfz.2 (Or.inl ⟨a, ha, Or.inr h2⟩)
          · have hua : u.1 = 2 * a + 1 := by
              have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_even] at this; exact this
            have h2 := hvu c
            rw [← hu, hua, vt_bwd] at h2
            exact hfz.2 (Or.inr (Or.inl ⟨a, ha, Or.inr h2⟩))
          · have hua : u.1 = 2 * a := by
              have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_odd] at this; exact this
            have h2 := hvu c
            rw [← hu, hua, vt_fwd, ← hx] at h2
            have hpres := hT.inv.wf.ul _ hT.inv.wf.active_mem
            exact newLR_not_old_tail (Nat.le_add_right n j) ha (by omega) (by omega) hpres h2
          · have hua : u.1 = 2 * a := by
              have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_odd] at this; exact this
            have hmiss := hS.inv.wf.ll a ha
            have hp := frozen_active_present ζ hK hk0 hul (hvu c) (hDact _ huD)
            rw [hua, show 2 * a / 2 = a by omega] at hp
            rw [hp] at hmiss
            exact absurd hmiss (by simp)
        obtain ⟨G, hG⟩ := faceId_of_not_outer (xor1_lt hul) hu'
        have hGs := sliceFaceSide_of_stage_dart hG
        rw [xor1_div] at hGs
        -- `G` is a right face of `P`
        have hGR : G ∈ RightFacesHalf ζ (Set.range P) := by
          rcases mem_sideEdgesHalf_false.1 (hD1 huD) with h | ⟨f, hf, hfs⟩
          · exact absurd h hnP
          · cases hb : decide ((u.1 ^^^ 1) % 2 = 1) with
            | false =>
              rw [hb] at hGs
              rcases hfs with h | h
              · rw [show (u.1 / 2) = e from rfl, h] at hGs
                rw [← Option.some.inj hGs]; exact hf
              · exact rightFaces_cross hnP true h (by simpa using hGs) hf
            | true =>
              rw [hb] at hGs
              rcases hfs with h | h
              · exact rightFaces_cross hnP false h (by simpa using hGs) hf
              · rw [show (u.1 / 2) = e from rfl, h] at hGs
                rw [← Option.some.inj hGs]; exact hf
        -- the previous dart
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        set w := (σ ^ c') dS with hw
        have hwu : σ w = u := by rw [hu, hw, pow_succ', Equiv.Perm.mul_apply]
        have h1 := phi_xor_eq_rot_inv hS u
        have e1 : (kmapCM (stageN ζ (n + j)) hS).rot⁻¹ u = w := by
          rw [← hwu]; simp [hσ]
        rw [e1] at h1
        have hscφ : (phiOf hS).SameCycle ⟨u.1 ^^^ 1, xor1_lt u.2⟩ w := ⟨1, by simpa using h1⟩
        have hwo : w.1 ∉ (stageN ζ (n + j)).outerCycle := fun hh =>
          hu' (CycPart.mem_of_sameCycle hS.perm (outerCycle_mem_cycles _) hh hscφ.symm)
        have hfw := faceId_rot_xor w hwo
        rw [show (kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot w = u from hwu, hG] at hfw
        have hws := sliceFaceSide_of_stage_dart hfw.symm
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hpc) with hpc' | hpc'
        · -- the previous dart is the root dart
          have hwρ : w = ρS := by rw [hw, ← hpc', hρ]
          rw [hwρ] at hws
          have e2 : ρS.1 / 2 = P 0 := by show 2 * P 0 / 2 = P 0; omega
          have e3 : decide (ρS.1 % 2 = 1) = false := by
            have : ρS.1 % 2 = 0 := by show 2 * P 0 % 2 = 0; omega
            simp [this]
          rw [e2, e3] at hws
          exact hJ G hGR ⟨P 0, ⟨0, rfl⟩, G, hws, ReflTransGen.refl⟩
        · -- the previous dart is a new dart of the closed right side
          have hwnew : 2 * (stageN ζ n).E.length ≤ w.1 := by
            by_contra hcon
            have hwold : w.1 < 2 * (stageN ζ n).E.length := not_le.1 hcon
            have hwtop : ¬ IsTop (stageN ζ n) w.1 := by
              intro htop
              have hwd : w = dS := hGS.uniq w dS htop hatop
                (Equiv.Perm.SameCycle.symm ⟨(c' : ℤ), by rw [zpow_natCast]⟩)
              have h0 : (σ ^ 0) dS = (σ ^ c') dS := by simpa using hwd.symm
              exact hne 0 c' (by omega) (by omega) h0
            have := hGS.step w hwold hwtop
            rw [hwu] at this
            exact hold this
          have hwD : w.1 / 2 ∈ D := by
            refine hD2 _ (mem_sideEdgesHalf_false.2 (Or.inr ⟨G, hGR, ?_⟩)) (by omega)
            cases hb : decide (w.1 % 2 = 1) with
            | false => rw [hb] at hws; exact Or.inl hws
            | true => rw [hb] at hws; exact Or.inr hws
          exact ih c' (by omega) hpc' (by omega) hwD
  -- conclusion
  refine (stageNext_iff_fret hS D ρS (2 * (stageN ζ n).active)).2 ⟨dS, rfl, ?_⟩
  have hfr := fret_of_orbit (σ := σ) (Q := fun Z : Fin (2 * (stageN ζ (n + j)).E.length) => Z.1 / 2 ∈ D)
    (x := dS) (a := p₀) (b := L) hp₀L (by
      rw [hLd]
      show 2 * (stageN ζ n).active / 2 ∈ D
      rw [show 2 * (stageN ζ n).active / 2 = (stageN ζ n).active by omega]
      exact (hSh _ (by omega)).2 hactL) (fun c hc hcL h => main c hc hcL h)
  rw [hρ, hLd] at hfr
  exact hfr

end BipolarBusemann.Internal.Section4

end
