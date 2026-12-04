module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2Adv

/-!
# `h2`: the wrap at the root vertex and the rotation law `LinC` (packet BALLDET-F, round 4)

* `wrap_next`: at a west time, let `D` be a new dart at a vertex of the lower-left boundary whose rotation
  successor in `S` is an old dart.  Then the vertex is the root vertex `x`, the orbit runs through old darts to the
  forward dart of the old active edge, and (by `sector_clear`) the first return of `S` from `D` to a set `Q` with
  the sector property is a given dart `ρ` of `Q` at `x`.
* `beta_law_inC` (**`LinC`**): for every dart `d` of `C = PrimeEdges ξ n` that is not a dart of `A` at a frozen
  vertex: the first return `y` of `S` to `C` is the first return to `C ∪ A`, unless `y` is the root dart of `C`
  (the forward dart of the edge `e₀` of `β_n` at `x`), in which case the first return to `C ∪ A` is the root dart
  `2 * ι (q 0)` of `A`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

theorem ll_not_active {ζ : ℕ → Step} {K a : ℕ} (ha : a ∈ (stageN ζ K).LL) : ¬ IsActiveEdge ζ a := by
  obtain ⟨t, x, y, -, hz, h1, h2⟩ := LL_created ζ K a ha
  exact ll_stub_not_active ζ hz h1 h2

/-- **The wrap at the root vertex.** -/
theorem wrap_next {ζ : ℕ → Step} {n j k0 : ℕ} (hW : (stageN ζ n).UL = [(stageN ζ n).active])
    (hfz : p41Fz (stageN ζ k0) ((stageN ζ n).edge (stageN ζ n).active).tail) (hK : k0 ≤ n + j)
    (Q : Set ℕ)
    (hQold : ∀ u, u < 2 * (stageN ζ n).E.length →
      (stageN ζ n).vt u = ((stageN ζ n).edge (stageN ζ n).active).tail → u / 2 ∈ Q →
      u = 2 * (stageN ζ n).active)
    (hQLL : ∀ a ∈ (stageN ζ (n + j)).LL, (stageN ζ n).E.length ≤ a → a ∈ Q) {ρ : ℕ}
    (hQadv : ∀ u : Fin (2 * (stageN ζ (n + j)).E.length),
      (stageN ζ (n + j)).vt u.1 = ((stageN ζ n).edge (stageN ζ n).active).tail → u.1 / 2 ∈ Q → u.1 ≠ ρ →
      u.1 ∉ (stageN ζ (n + j)).outerCycle →
      ((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot u).1 / 2 ∈ Q ∧
        ((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot u).1 ≠ ρ)
    (hρS : ρ < 2 * (stageN ζ (n + j)).E.length)
    (hρv : (stageN ζ (n + j)).vt ρ = ((stageN ζ n).edge (stageN ζ n).active).tail)
    (hρQ : ρ / 2 ∈ Q) (hρLL : ∀ a ∈ (stageN ζ (n + j)).LL, ρ ≠ 2 * a)
    (D : Fin (2 * (stageN ζ (n + j)).E.length)) (hDnew : 2 * (stageN ζ n).E.length ≤ D.1)
    (hz : ((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot D).1 < 2 * (stageN ζ n).E.length)
    (hvD : (stageN ζ (n + j)).vt D.1 ∈ ssV (stageN ζ (n + j))) :
    StageNext (stageN ζ (n + j)) Q D.1 ρ := by
  classical
  have hT := good_stageN ζ n
  have hS := good_stageN ζ (n + j)
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  have hSS := sameStart_stageN ζ n j
  have hGS := glueSys_stage ζ n j
  set σ := (kmapCM (stageN ζ (n + j)) hS).rot with hσ
  set z := σ D with hzdef
  have hzD : ∀ i, (σ ^ i) z = (σ ^ (i + 1)) D := fun i => by
    rw [hzdef, ← Equiv.Perm.mul_apply, ← pow_succ]
  -- a top dart on the orbit
  have hex : ∃ i, IsTop (stageN ζ n) ((σ ^ i) z).1 := by
    have hpos := orderOf_pos σ
    rcases hGS.old_orbit (y := z) hz (orderOf σ - 1) with ⟨i, -, hT'⟩ | hO
    · exact ⟨i, hT'⟩
    · exfalso
      rw [hzD, show orderOf σ - 1 + 1 = orderOf σ by omega, pow_orderOf_eq_one] at hO
      have : D.1 < 2 * (stageN ζ n).E.length := hO
      omega
  set j₀ := Nat.find hex with hj₀
  have htop : IsTop (stageN ζ n) ((σ ^ j₀) z).1 := Nat.find_spec hex
  have hvt : ∀ i, (stageN ζ (n + j)).vt ((σ ^ i) D).1 = (stageN ζ (n + j)).vt D.1 := fun i =>
    (Good.vt_sameCycle hS (x := D) (y := (σ ^ i) D) ⟨(i : ℤ), by rw [zpow_natCast]⟩).symm
  have htoplt := IsTop.lt hT htop
  have hdS : ((σ ^ j₀) z).1 = 2 * (stageN ζ n).active := by
    apply top_at_ssV (j := j) hW htop
    rw [← hSS.vt_eq htoplt, hzD, hvt]
    exact hvD
  have hal := mem_L_lt hT (List.mem_cons_self (a := (stageN ζ n).active) (l := (stageN ζ n).UR))
  have hvx : (stageN ζ (n + j)).vt D.1 = ((stageN ζ n).edge (stageN ζ n).active).tail := by
    rw [← hvt (j₀ + 1), ← hzD, hdS, hSS.vt_eq hal, vt_fwd]
  -- the darts before the top dart are old, not top, hence not in `Q`
  have hmid : ∀ i, i < j₀ → ((σ ^ i) z).1 / 2 ∉ Q := by
    intro i hi hQ
    have hnt : ¬ IsTop (stageN ζ n) ((σ ^ i) z).1 := Nat.find_min hex hi
    have hold : ((σ ^ i) z).1 < 2 * (stageN ζ n).E.length := by
      rcases hGS.old_orbit (y := z) hz i with ⟨i', hi', hT'⟩ | hO
      · exact absurd hT' (Nat.find_min hex (by omega))
      · exact hO
    have hv : (stageN ζ n).vt ((σ ^ i) z).1 = ((stageN ζ n).edge (stageN ζ n).active).tail := by
      rw [← hSS.vt_eq hold, hzD, hvt, hvx]
    have := hQold _ hold hv hQ
    apply hnt
    rw [this]
    exact Or.inl ⟨_, hT.inv.wf.active_mem, rfl⟩
  set dS := (σ ^ j₀) z with hdSdef
  have hDd : (σ ^ (j₀ + 1)) D = dS := (hzD j₀).symm
  have hshift : ∀ c, (σ ^ (j₀ + 1 + c)) D = (σ ^ c) dS := fun c => by
    rw [← hDd, ← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
  have hbefore : ∀ c, 0 < c → c < j₀ + 1 → ((σ ^ c) D).1 / 2 ∉ Q := by
    intro c hc0 hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [← hzD]
    exact hmid c' (by omega)
  by_cases hρold : ρ < 2 * (stageN ζ n).E.length
  · have hρeq : ρ = 2 * (stageN ζ n).active :=
      hQold ρ hρold (by rw [← hSS.vt_eq hρold]; exact hρv) hρQ
    refine (stageNext_iff_fret hS Q D ρ).2 ⟨dS, by rw [hdS, hρeq], ?_⟩
    have := fret_of_orbit0 (σ := σ) (Q := fun Z : Fin (2 * (stageN ζ (n + j)).E.length) => Z.1 / 2 ∈ Q)
      (x := D) (b := j₀ + 1) (by omega) (by
        rw [hDd]
        show dS.1 / 2 ∈ Q
        rw [hdS, ← hρeq]; exact hρQ) (fun c hc hcb => hbefore c hc hcb)
    rwa [hDd] at this
  · let ρS : Fin (2 * (stageN ζ (n + j)).E.length) := ⟨ρ, hρS⟩
    have hsc : σ.SameCycle dS ρS := by
      apply (Good.vt_eq_iff hS).1
      show (stageN ζ (n + j)).vt dS.1 = (stageN ζ (n + j)).vt ρ
      rw [hρv, hdS, hSS.vt_eq hal, vt_fwd]
    have hexp : ∃ p, ((σ ^ p) dS).1 = ρ := by
      obtain ⟨p, hp⟩ := hsc.exists_nat_pow_eq
      exact ⟨p, by rw [hp]⟩
    set p := Nat.find hexp with hpdef
    have hp : ((σ ^ p) dS).1 = ρ := Nat.find_spec hexp
    have hclear := sector_clear hW hfz hK Q (not_lt.1 hρold) hρLL hQLL hQadv dS hdS hp
      (fun i hi => Nat.find_min hexp hi)
    refine (stageNext_iff_fret hS Q D ρ).2 ⟨(σ ^ p) dS, hp, ?_⟩
    have := fret_of_orbit0 (σ := σ) (Q := fun Z : Fin (2 * (stageN ζ (n + j)).E.length) => Z.1 / 2 ∈ Q)
      (x := D) (b := j₀ + 1 + p) (by omega) (by
        rw [hshift]
        show ((σ ^ p) dS).1 / 2 ∈ Q
        rw [hp]; exact hρQ) (fun c hc hcb => by
        by_cases h : c < j₀ + 1
        · exact hbefore c hc h
        · obtain ⟨c', rfl⟩ : ∃ c', c = j₀ + 1 + c' := ⟨c - (j₀ + 1), by omega⟩
          rw [hshift]
          exact hclear c' (by omega))
    rwa [hshift] at this

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc hg hq in
/-- **`LinC`.** -/
theorem beta_law_inC
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    (hUL : ∀ L : ℕ, ∀ᶠ a in Filter.atBot,
      L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {j k0 d i0 : ℕ} (hK : k0 ≤ n + j)
    (hfzx : p41Fz (stageN (shiftSeq ξ 0) k0)
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (hdS : d < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) (n + j)).vt d))
    (hdC : d / 2 ∈ PrimeEdges ξ n)
    (hdA : d / 2 ∉ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (he0C : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) ∈ PrimeEdges ξ n)
    (he0S : 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) <
      2 * (stageN (shiftSeq ξ 0) (n + j)).E.length)
    (he0v : (stageN (shiftSeq ξ 0) (n + j)).vt (2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)) =
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (hq0S : hatEdgeId ξ n (q 0) < (stageN (shiftSeq ξ 0) (n + j)).E.length) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n) d y) :
    (y ≠ 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) →
        StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪
          hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y) ∧
      (y = 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) →
        StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪
          hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d
          (2 * hatEdgeId ξ n (q 0))) := by
  classical
  have hT := good_stageN (shiftSeq ξ 0) n
  have hS := good_stageN (shiftSeq ξ 0) (n + j)
  have hle := stageN_E_mono (shiftSeq ξ 0) (Nat.le_add_right n j)
  have hW' : (stageN (shiftSeq ξ 0) n).UL = [(stageN (shiftSeq ξ 0) n).active] := hW
  by_cases hLL : ∃ a ∈ (stageN (shiftSeq ξ 0) (n + j)).LL, d = 2 * a + 1
  swap
  · have := beta_law_inC_inner hc hg hq hW hJ hside (i0 := i0) hK hdS hfz hdC hdA
      (fun a ha h => hLL ⟨a, ha, h⟩) hy
    exact ⟨fun _ => this.1, fun h => absurd h this.2⟩
  obtain ⟨a, ha, rfl⟩ := hLL
  have hda : (2 * a + 1) / 2 = a := by omega
  rw [hda] at hdC hdA
  have hfzK := p41_fz_stageN (shiftSeq ξ 0) hK hfz
  let D : Fin (2 * (stageN (shiftSeq ξ 0) (n + j)).E.length) := ⟨2 * a + 1, hdS⟩
  set σ := (kmapCM (stageN (shiftSeq ξ 0) (n + j)) hS).rot with hσ
  set z := σ D with hzdef
  have hout : D.1 ∈ (stageN (shiftSeq ξ 0) (n + j)).outerCycle :=
    mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩)))
  have h1 := phi_xor_eq_rot_inv hS z
  have e1 : (kmapCM (stageN (shiftSeq ξ 0) (n + j)) hS).rot⁻¹ z = D := by simp [hzdef, hσ]
  rw [e1] at h1
  have hscφ : (phiOf hS).SameCycle D ⟨z.1 ^^^ 1, xor1_lt z.2⟩ :=
    (Equiv.Perm.SameCycle.symm ⟨1, by simpa using h1⟩)
  have hzo : z.1 ^^^ 1 ∈ (stageN (shiftSeq ξ 0) (n + j)).outerCycle :=
    CycPart.mem_of_sameCycle hS.perm (outerCycle_mem_cycles _) hout hscφ
  have hvz : (stageN (shiftSeq ξ 0) (n + j)).vt z.1 = (stageN (shiftSeq ξ 0) (n + j)).vt (2 * a + 1) :=
    (Good.vt_sameCycle hS (x := D) (y := z) ⟨1, by rw [zpow_one]⟩).symm
  have hvss : (stageN (shiftSeq ξ 0) (n + j)).vt (2 * a + 1) ∈ ssV (stageN (shiftSeq ξ 0) (n + j)) := by
    rw [vt_bwd]; exact (hS.inv.src_ll a ha).2
  have he0act : IsActiveEdge (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)) := by
    rw [hatEdgeId_lam]; exact ⟨_, rfl⟩
  have hq0act : IsActiveEdge (shiftSeq ξ 0) (hatEdgeId ξ n (q 0)) := by
    obtain ⟨i', hi'⟩ := (hq.2.1 0).1
    rw [← hi', hatEdgeId_lam]; exact ⟨_, rfl⟩
  have hzold_or : z.1 < 2 * (stageN (shiftSeq ξ 0) n).E.length ∨
      ∃ a', a' ∈ (stageN (shiftSeq ξ 0) (n + j)).LL ∧ (stageN (shiftSeq ξ 0) n).E.length ≤ a' ∧
        z.1 = 2 * a' := by
    rcases mem_outerCycle_iff.1 hzo with ⟨a', ha', h'⟩ | ⟨a', ha', h'⟩ | ⟨a', ha', h'⟩ | ⟨a', ha', h'⟩
    · exfalso
      have hza : z.1 = 2 * a' + 1 := by
        have := congrArg (· ^^^ 1) h'; simp only [xor1_xor1, xor1_even] at this; exact this
      rw [hza, vt_bwd] at hvz
      exact hfzK.2 (Or.inl ⟨a', ha', Or.inr hvz⟩)
    · exfalso
      have hza : z.1 = 2 * a' + 1 := by
        have := congrArg (· ^^^ 1) h'; simp only [xor1_xor1, xor1_even] at this; exact this
      rw [hza, vt_bwd] at hvz
      exact hfzK.2 (Or.inr (Or.inl ⟨a', ha', Or.inr hvz⟩))
    · have hza : z.1 = 2 * a' := by
        have := congrArg (· ^^^ 1) h'; simp only [xor1_xor1, xor1_odd] at this; exact this
      rcases LR_created (n + j) a' ha' with h0 | ⟨t, ht, hzt, hUR, hat, hlam⟩
      · left
        have := hT.E_pos
        omega
      · exfalso
        have h2' : a' < (stageN (shiftSeq ξ 0) (t + 1)).E.length := by
          rw [← hlam]; exact KState.lamId_lt _ (t + 1)
        have h3' : ((stageN (shiftSeq ξ 0) (t + 1)).edge a').tail =
            ((stageN (shiftSeq ξ 0) t).edge (stageN (shiftSeq ξ 0) t).active).head := by
          have hstep : (stageN (shiftSeq ξ 0) t).step Step.east = (stageN (shiftSeq ξ 0) t).stepEast := rfl
          have hE : (stageN (shiftSeq ξ 0) (t + 1)).E = (stageN (shiftSeq ξ 0) t).E ++
              [⟨((stageN (shiftSeq ξ 0) t).edge (stageN (shiftSeq ξ 0) t).active).head,
                (stageN (shiftSeq ξ 0) t).nv, false⟩] := by
            rw [stageN_succ413, hzt, hstep, (stepEast_nil_fields _ hUR).1]
          rw [hat, edge_def, hE]
          simp
        have hact_lt := (good_stageN (shiftSeq ξ 0) t).inv.wf.ul_lt _
          (good_stageN (shiftSeq ξ 0) t).inv.wf.active_mem
        have hact_p := (good_stageN (shiftSeq ξ 0) t).inv.wf.ul _
          (good_stageN (shiftSeq ξ 0) t).inv.wf.active_mem
        have hlt2 : (stageN (shiftSeq ξ 0) t).active < (stageN (shiftSeq ξ 0) (n + j)).E.length :=
          lt_of_lt_of_le hact_lt (stageN_E_mono _ (by omega))
        have hp2 := stageN_present (shiftSeq ξ 0) (show t ≤ n + j by omega) hact_lt hact_p
        apply hS.inv.src_pres _ hlt2 hp2
        rw [(stageN_edge_ends (shiftSeq ξ 0) (show t ≤ n + j by omega) hact_lt).2, ← h3',
          ← (stageN_edge_ends (shiftSeq ξ 0) (show t + 1 ≤ n + j by omega) h2').1, ← vt_fwd, ← hza, hvz]
        exact hvss
    · have hza : z.1 = 2 * a' := by
        have := congrArg (· ^^^ 1) h'; simp only [xor1_xor1, xor1_odd] at this; exact this
      by_cases hnew : (stageN (shiftSeq ξ 0) n).E.length ≤ a'
      · exact Or.inr ⟨a', ha', hnew, hza⟩
      · left; omega
  rcases hzold_or with hzold | ⟨a', ha', hnew, hza⟩
  · -- the wrap
    have hanew : (stageN (shiftSeq ξ 0) n).E.length ≤ a := by
      by_contra hcon
      obtain ⟨f, hPf, s, hs⟩ := hdC
      obtain ⟨t, x, y', -, hzt, h1', h2'⟩ := LL_created (shiftSeq ξ 0) (n + j) a ha
      cases s with
      | true => rw [stub_faceSide_true _ hzt h1' h2'] at hs; exact absurd hs (by simp)
      | false =>
        rw [stub_faceSide_false _ hzt h1' h2'] at hs
        have htn : t < n := by
          by_contra hcon'
          have := stageN_E_mono (shiftSeq ξ 0) (not_lt.1 hcon')
          omega
        exact prime_not_old hPf ⟨t, htn, x, y', hzt, (Option.some.inj hs).symm⟩
    have hDnew : 2 * (stageN (shiftSeq ξ 0) n).E.length ≤ D.1 := by
      show 2 * (stageN (shiftSeq ξ 0) n).E.length ≤ 2 * a + 1
      omega
    have yC := wrap_next hW' hfzx hK (PrimeEdges ξ n)
      (fun u hu hv hQ => old_dart_at_root hW hu hv (Or.inl hQ))
      (fun a'' ha'' hn'' => new_ll_prime hc hUL ha'' hn'')
      (ρ := 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0))
      (fun u hv hQ _ ho => beta_Cadv hc hg hq hW hJ hside hK hfzx i0 u hv hQ ho)
      he0S he0v (by rw [show 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) / 2 =
        hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) by omega]; exact he0C)
      (fun a'' ha'' h => ll_not_active ha'' (by
        have : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) = a'' := by omega
        rw [← this]; exact he0act)) D hDnew hzold hvss
    have hq0v : (stageN (shiftSeq ξ 0) (n + j)).vt (2 * hatEdgeId ξ n (q 0)) =
        ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail := by
      rw [vt_root_of_edgeEnd hP.1 hq0S]; exact endId_false_eq' _ n
    have yG := wrap_next hW' hfzx hK (PrimeEdges ξ n ∪
        hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
      (fun u hu hv hQ => old_dart_at_root hW hu hv (by
        rcases hQ with h | ⟨eh, heh, hde⟩
        · exact Or.inl h
        · obtain ⟨i, rfl⟩ := sideEdges_active hg hq true eh heh
          exact Or.inr ⟨i, hde.symm⟩))
      (fun a'' ha'' hn'' => Or.inl (new_ll_prime hc hUL ha'' hn''))
      (ρ := 2 * hatEdgeId ξ n (q 0))
      (fun u hv hQ hne ho => beta_Gadv hq hW hJ hside hP hK hfzx u hv hQ hne ho)
      (by omega) hq0v (by
        rw [show 2 * hatEdgeId ξ n (q 0) / 2 = hatEdgeId ξ n (q 0) by omega]
        exact Or.inr ⟨q 0, mem_sideEdgesHalf_true.2 (Or.inl ⟨0, rfl⟩), rfl⟩)
      (fun a'' ha'' h => ll_not_active ha'' (by
        have : hatEdgeId ξ n (q 0) = a'' := by omega
        rw [← this]; exact hq0act)) D hDnew hzold hvss
    exact ⟨fun hne => absurd (hy.unique yC) hne, fun _ => yG⟩
  · -- the successor is the forward dart of a new lower-left stub
    have hzC : z.1 / 2 ∈ PrimeEdges ξ n := by
      rw [hza, show 2 * a' / 2 = a' by omega]; exact new_ll_prime hc hUL ha' hnew
    have hyz : y = z.1 := hy.unique (stageNext_rot hS D hzC)
    refine ⟨fun _ => ?_, fun heq => ?_⟩
    · rw [hyz]; exact stageNext_rot hS D (Or.inl hzC)
    · exfalso
      rw [hyz, hza] at heq
      have : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) = a' := by omega
      exact ll_not_active ha' (this ▸ he0act)

end BipolarBusemann.Internal.Section4

end
