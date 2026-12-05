module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueStar
public import BipolarBusemann.Internal.Section4.BallDetBetaLaw
public import BipolarBusemann.Internal.Section4.BallDetH1BStage

/-!
# `h1`: the first return of the left piece to its root (packet H1B-F)

The mirror image of `star_next` (clause 3) for the closed left side.

`star_prev`: let `P` be an infinite geodesic of `M(ζ)` from the head `x` of the active edge of `T = stageN ζ n`
(an east time of `T`: `T.UR = []`), without a face on both sides (J1), with `P 0` a new edge, and let `D` be a piece
consisting, away from the old edges, of the edges of the closed left side of `P`, whose old edges are the upper-left
edges of `T`.  In a later stage `S` in which `x` is frozen and every outer dart at `x` is old, the first return of the
rotation of `S` to `D` from the reverse dart of the active edge of `T` is the root dart `2 * P 0`.

Proof: forwards along the rotation at `x` from a dart `u` of `D` strictly between the reverse dart of the active edge
and the root.  An old dart of `D` at `x` is the reverse dart of the active edge (`ul_head_active`).  For a new dart
`u`, the face on the left of `u` is recorded and is a left face of `P`; it is the face on the right of the next dart
`v`, which is therefore again a dart of the closed left side; `v` is new (an old dart after a new one would force the
root dart to be old, `GlueSys.old_orbit`); at the root dart the face on the right of `P 0` would be a left face of
`P`, contradicting J1.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

/-- at an east time, an upper-left edge ending at the head of the active edge is the active edge -/
theorem ul_head_active {T : KState} (hT : Good T) (hUR : T.UR = []) {e : ℕ} (he : e ∈ T.UL)
    (hh : (T.edge e).head = (T.edge T.active).head) : e = T.active := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  by_cases hlast : i + 1 < T.UL.length
  · exfalso
    obtain ⟨a, -, hr, -, -⟩ := ul_chain_rot hT hUR hlast
    have hlt : 2 * T.UL[i] + 1 < 2 * T.E.length := by
      have := ul_lt_E hT (List.getElem_mem hi); omega
    have hv := (Internal.Quadrant.rotIter_vt hT a _ hlt _ hr).2
    rw [vt_fwd, vt_bwd, hh] at hv
    have he' : T.UL[i + 1] ∈ T.UL := List.getElem_mem hlast
    apply hT.inv.snk_pres _ (ul_lt_E hT he') (hT.inv.wf.ul _ he')
    rw [hv, urV_eq_map]
    exact List.mem_cons_self
  · have : i = T.UL.length - 1 := by omega
    subst this
    exact ul_getLast_eq_active hT (by omega)

variable {ζ : ℕ → Step}

/-- **The first return of the left piece from the reverse dart of the old active edge is the root dart.** -/
theorem star_prev {n j : ℕ} {X : XDPKind} {x : ℕ} {P : ℕ → ℕ} {D : Set ℕ}
    (hP : IsInfGeodesic X ζ x P)
    (hJ : ∀ f, f ∈ RightFacesHalf ζ (Set.range P) → f ∈ LeftFacesHalf ζ (Set.range P) → False)
    (hx : ((stageN ζ n).edge (stageN ζ n).active).head = x)
    (hUR : (stageN ζ n).UR = [])
    (hD1 : D ⊆ SideEdgesHalf ζ (Set.range P) true)
    (hD2 : ∀ e, e ∈ SideEdgesHalf ζ (Set.range P) true → (stageN ζ n).E.length ≤ e → e ∈ D)
    (hSh : ∀ e, e < (stageN ζ n).E.length → (e ∈ D ↔ e ∈ (stageN ζ n).UL))
    (hP0new : (stageN ζ n).E.length ≤ P 0)
    (hP0S : P 0 < (stageN ζ (n + j)).E.length)
    (hout : ∀ u, u ∈ (stageN ζ (n + j)).outerCycle → (stageN ζ (n + j)).vt u = x →
      u < 2 * (stageN ζ n).E.length) :
    StageNext (stageN ζ (n + j)) D (2 * (stageN ζ n).active + 1) (2 * P 0) := by
  classical
  have hT := good_stageN ζ n
  have hS := good_stageN ζ (n + j)
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  have hSS := sameStart_stageN ζ n j
  have hGS := glueSys_stage ζ n j
  have hactUL : (stageN ζ n).active ∈ (stageN ζ n).UL := hT.inv.wf.active_mem
  have hal := ul_lt_E hT hactUL
  let dS : Fin (2 * (stageN ζ (n + j)).E.length) := ⟨2 * (stageN ζ n).active + 1, by omega⟩
  let ρS : Fin (2 * (stageN ζ (n + j)).E.length) := ⟨2 * P 0, by omega⟩
  set σ := (kmapCM (stageN ζ (n + j)) hS).rot with hσ
  have hvd : (stageN ζ (n + j)).vt dS.1 = x := by
    show (stageN ζ (n + j)).vt (2 * (stageN ζ n).active + 1) = x
    rw [hSS.vt_eq (by omega), vt_bwd, hx]
  have hvρ : (stageN ζ (n + j)).vt ρS.1 = x := vt_root_of_edgeEnd hP.1 hP0S
  have hsc : σ.SameCycle dS ρS := (Good.vt_eq_iff hS).1 (hvd.trans hvρ.symm)
  obtain ⟨L, hL0, hLd, hLmin⟩ := GlueSys.exists_period σ dS
  have hmod : ∀ t, (σ ^ t) dS = (σ ^ (t % L)) dS := fun t => perm_pow_mod σ hLd t
  obtain ⟨p, hp⟩ := hsc.exists_nat_pow_eq
  set p₀ := p % L with hp₀
  have hp₀L : p₀ < L := Nat.mod_lt _ hL0
  have hρ : (σ ^ p₀) dS = ρS := by rw [← hmod]; exact hp
  have hp₀pos : 0 < p₀ := by
    rcases Nat.eq_zero_or_pos p₀ with h0 | h0
    · exfalso
      rw [h0] at hρ
      have : dS.1 = ρS.1 := by simpa using congrArg Fin.val hρ
      have h1 : dS.1 = 2 * (stageN ζ n).active + 1 := rfl
      have h2 : ρS.1 = 2 * P 0 := rfl
      omega
    · exact h0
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
  have hρnew : ¬ ρS.1 < 2 * (stageN ζ n).E.length := by
    show ¬ 2 * P 0 < 2 * (stageN ζ n).E.length
    omega
  have hdold : dS.1 < 2 * (stageN ζ n).E.length := by
    show 2 * (stageN ζ n).active + 1 < 2 * (stageN ζ n).E.length
    omega
  -- the main claim
  have main : ∀ m c, c + m = p₀ → 0 < c → 0 < m → ((σ ^ c) dS).1 / 2 ∈ D → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c hcm hc hm huD
      have hcL : c < L := by omega
      set u := (σ ^ c) dS with hu
      have hul := u.2
      by_cases hold : u.1 < 2 * (stageN ζ n).E.length
      · -- an old dart of the piece at `x` is the reverse dart of the active edge
        have heL := (hSh _ (by omega)).1 huD
        have hvT : (stageN ζ n).vt u.1 = x := by rw [← hSS.vt_eq hold]; exact hvu c
        rcases Nat.even_or_odd' u.1 with ⟨e, he | he⟩
        · rw [he] at hvT heL
          rw [show 2 * e / 2 = e by omega] at heL
          rw [vt_fwd, ← hx] at hvT
          apply hT.inv.snk_pres _ (ul_lt_E hT heL) (hT.inv.wf.ul _ heL)
          rw [hvT, urV_eq_map]
          exact List.mem_cons_self
        · rw [he] at hvT heL
          rw [show (2 * e + 1) / 2 = e by omega] at heL
          rw [vt_bwd, ← hx] at hvT
          have hea := ul_head_active hT hUR heL hvT
          have : u = dS := Fin.ext (by
            show u.1 = 2 * (stageN ζ n).active + 1
            rw [he, hea])
          have h0 : (σ ^ 0) dS = (σ ^ c) dS := by simpa using this.symm
          exact hne 0 c hc hcL h0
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
            exact hne c p₀ (by omega) hp₀L this
          · have hee : e = e' := by omega
            have h1 := edgeEnd_head_eq ζ heS
            have h2 := hvu c
            rw [← hu, he', vt_bwd, ← hee] at h2
            rw [h2, ← hi, (hP.2.1 i).2] at h1
            have := isInfGeodesic_tail_injective hP (h1.trans hP.1.symm)
            omega
        -- `u` is not on the outer cycle
        have huo : u.1 ∉ (stageN ζ (n + j)).outerCycle := fun hout' =>
          hold (hout _ hout' (hvu c))
        obtain ⟨G, hG⟩ := faceId_of_not_outer hul huo
        have hGs := sliceFaceSide_of_stage_dart hG
        -- `G` is a left face of `P`
        have hGL : G ∈ LeftFacesHalf ζ (Set.range P) := by
          rcases mem_sideEdgesHalf_true.1 (hD1 huD) with h | ⟨f, hf, hfs⟩
          · exact absurd h hnP
          · exact leftFaces_of_edge hnP hf hfs hGs
        -- the next dart
        set v := (σ ^ (c + 1)) dS with hv
        have hvu' : σ u = v := by rw [hu, hv, pow_succ', Equiv.Perm.mul_apply]
        have hfv := faceId_rot_xor u huo
        rw [show (kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot u = v from hvu', hG] at hfv
        have hvs := sliceFaceSide_of_stage_dart hfv
        rw [xor1_div] at hvs
        rcases Nat.eq_or_lt_of_le (show 1 ≤ m by omega) with hm1 | hm1
        · -- the next dart is the root dart
          have hvρ' : v = ρS := by rw [hv, ← hρ]; congr 2; omega
          rw [hvρ'] at hvs
          have e2 : ρS.1 / 2 = P 0 := by show 2 * P 0 / 2 = P 0; omega
          have e3 : decide ((ρS.1 ^^^ 1) % 2 = 1) = true := by
            have : ρS.1 = 2 * P 0 := rfl
            rw [this, xor1_even]
            simp
          rw [e2, e3] at hvs
          exact hJ G ⟨P 0, ⟨0, rfl⟩, G, hvs, ReflTransGen.refl⟩ hGL
        · -- the next dart is a new dart of the closed left side
          have hvnew : 2 * (stageN ζ n).E.length ≤ v.1 := by
            by_contra hcon
            have hvold : v.1 < 2 * (stageN ζ n).E.length := not_le.1 hcon
            have e : ∀ i, (σ ^ i) v = (σ ^ (c + 1 + i)) dS := fun i => by
              rw [hv, ← Equiv.Perm.mul_apply, ← pow_add, show i + (c + 1) = c + 1 + i by omega]
            rcases hGS.old_orbit (y := v) hvold (m - 1) with ⟨i, hi, hTop⟩ | hO
            · rcases hGS.old_orbit (y := dS) hdold c with ⟨i', hi', hTop'⟩ | hO'
              · rw [e i] at hTop
                have hsame : σ.SameCycle ((σ ^ i') dS) ((σ ^ (c + 1 + i)) dS) :=
                  (Equiv.Perm.SameCycle.symm ⟨(i' : ℤ), by rw [zpow_natCast]⟩).trans
                    ⟨((c + 1 + i : ℕ) : ℤ), by rw [zpow_natCast]⟩
                exact hne i' (c + 1 + i) (by omega) (by omega) (hGS.uniq _ _ hTop' hTop hsame)
              · exact hold hO'
            · rw [e (m - 1), show c + 1 + (m - 1) = p₀ by omega, hρ] at hO
              exact hρnew hO
          have hvD : v.1 / 2 ∈ D := by
            refine hD2 _ (mem_sideEdgesHalf_true.2 (Or.inr ⟨G, hGL, ?_⟩)) (by omega)
            cases hb : decide ((v.1 ^^^ 1) % 2 = 1) with
            | false => rw [hb] at hvs; exact Or.inl hvs
            | true => rw [hb] at hvs; exact Or.inr hvs
          exact ih (m - 1) (by omega) (c + 1) (by omega) (by omega) (by omega) hvD
  -- conclusion
  refine (stageNext_iff_fret hS D dS (2 * P 0)).2 ⟨ρS, rfl, ?_⟩
  have hfr := fret_of_orbit0 (σ := σ) (Q := fun Z : Fin (2 * (stageN ζ (n + j)).E.length) => Z.1 / 2 ∈ D)
    (x := dS) (b := p₀) hp₀pos (by
      rw [hρ]
      show 2 * P 0 / 2 ∈ D
      rw [show 2 * P 0 / 2 = P 0 by omega]
      exact hD2 _ (mem_sideEdgesHalf_true.2 (Or.inl ⟨0, rfl⟩)) hP0new)
    (fun c hc hcp h => main (p₀ - c) c (by omega) hc (by omega) h)
  rw [hρ] at hfr
  exact hfr

end BipolarBusemann.Internal.Section4

end
