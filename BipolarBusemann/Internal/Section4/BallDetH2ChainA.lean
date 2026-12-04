module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2Chain

/-!
# `h2`: the shared chain `β_n` inside the piece `A` (packet BALLDET-F, round 4)

* `stageNext_exists`: a dart of `Q` has a first return to `Q`.
* `ll_rev_succ`: the rotation successor of the reverse dart of a lower-left stub at a frozen vertex is an old dart
  or the forward dart of a new lower-left stub.
* `wrap_vertex`: a new dart at a vertex of the lower-left boundary with an old rotation successor is at the root
  vertex.
* `chain_A`: at a frozen vertex, the first return of the stage to `A` from the forward dart of a shared edge is the
  reverse dart of a shared edge (the previous edge of `β_n`), or the root dart `2 * ι (q 0)` of `A` (at the root
  vertex): the chain rule that identifies `β_n` inside `A`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

theorem stageNext_exists {S : KState} (hS : Good S) {Q : Set ℕ} {d : ℕ} (hd : d < 2 * S.E.length)
    (hQ : d / 2 ∈ Q) : ∃ y, StageNext S Q d y := by
  obtain ⟨j, hj, hP, hmin⟩ := exists_first_return (kmapCM S hS).rot
    (fun Z : Fin (2 * S.E.length) => Z.1 / 2 ∈ Q) ⟨d, hd⟩ hQ
  exact ⟨_, (stageNext_iff_fret hS Q ⟨d, hd⟩ _).2 ⟨_, rfl, j, hj, rfl, hP, hmin⟩⟩

theorem ll_rev_succ {ζ : ℕ → Step} {n j k0 a : ℕ} (hK : k0 ≤ n + j) (ha : a ∈ (stageN ζ (n + j)).LL)
    (haS : 2 * a + 1 < 2 * (stageN ζ (n + j)).E.length)
    (hfz : p41Fz (stageN ζ k0) ((stageN ζ (n + j)).vt (2 * a + 1))) :
    ((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot ⟨2 * a + 1, haS⟩).1 <
        2 * (stageN ζ n).E.length ∨
      ∃ a', a' ∈ (stageN ζ (n + j)).LL ∧ (stageN ζ n).E.length ≤ a' ∧
        ((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot ⟨2 * a + 1, haS⟩).1 = 2 * a' := by
  have hT := good_stageN ζ n
  have hS := good_stageN ζ (n + j)
  have hfzK := p41_fz_stageN ζ hK hfz
  let D : Fin (2 * (stageN ζ (n + j)).E.length) := ⟨2 * a + 1, haS⟩
  set σ := (kmapCM (stageN ζ (n + j)) hS).rot with hσ
  set z := σ D with hzdef
  have hout : D.1 ∈ (stageN ζ (n + j)).outerCycle :=
    mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩)))
  have h1 := phi_xor_eq_rot_inv hS z
  have e1 : (kmapCM (stageN ζ (n + j)) hS).rot⁻¹ z = D := by simp [hzdef, hσ]
  rw [e1] at h1
  have hscφ : (phiOf hS).SameCycle D ⟨z.1 ^^^ 1, xor1_lt z.2⟩ :=
    (Equiv.Perm.SameCycle.symm ⟨1, by simpa using h1⟩)
  have hzo : z.1 ^^^ 1 ∈ (stageN ζ (n + j)).outerCycle :=
    CycPart.mem_of_sameCycle hS.perm (outerCycle_mem_cycles _) hout hscφ
  have hvz : (stageN ζ (n + j)).vt z.1 = (stageN ζ (n + j)).vt (2 * a + 1) :=
    (Good.vt_sameCycle hS (x := D) (y := z) ⟨1, by rw [zpow_one]⟩).symm
  have hvss : (stageN ζ (n + j)).vt (2 * a + 1) ∈ ssV (stageN ζ (n + j)) := by
    rw [vt_bwd]; exact (hS.inv.src_ll a ha).2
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
      have h2' : a' < (stageN ζ (t + 1)).E.length := by
        rw [← hlam]; exact KState.lamId_lt _ (t + 1)
      have h3' : ((stageN ζ (t + 1)).edge a').tail = ((stageN ζ t).edge (stageN ζ t).active).head := by
        have hstep : (stageN ζ t).step Step.east = (stageN ζ t).stepEast := rfl
        have hE : (stageN ζ (t + 1)).E = (stageN ζ t).E ++
            [⟨((stageN ζ t).edge (stageN ζ t).active).head, (stageN ζ t).nv, false⟩] := by
          rw [stageN_succ413, hzt, hstep, (stepEast_nil_fields _ hUR).1]
        rw [hat, edge_def, hE]
        simp
      have hact_lt := (good_stageN ζ t).inv.wf.ul_lt _ (good_stageN ζ t).inv.wf.active_mem
      have hact_p := (good_stageN ζ t).inv.wf.ul _ (good_stageN ζ t).inv.wf.active_mem
      have hlt2 : (stageN ζ t).active < (stageN ζ (n + j)).E.length :=
        lt_of_lt_of_le hact_lt (stageN_E_mono _ (by omega))
      have hp2 := stageN_present ζ (show t ≤ n + j by omega) hact_lt hact_p
      apply hS.inv.src_pres _ hlt2 hp2
      rw [(stageN_edge_ends ζ (show t ≤ n + j by omega) hact_lt).2, ← h3',
        ← (stageN_edge_ends ζ (show t + 1 ≤ n + j by omega) h2').1, ← vt_fwd, ← hza, hvz]
      exact hvss
  · have hza : z.1 = 2 * a' := by
      have := congrArg (· ^^^ 1) h'; simp only [xor1_xor1, xor1_odd] at this; exact this
    by_cases hnew : (stageN ζ n).E.length ≤ a'
    · exact Or.inr ⟨a', ha', hnew, hza⟩
    · left; omega

theorem wrap_vertex {ζ : ℕ → Step} {n j : ℕ} (hW : (stageN ζ n).UL = [(stageN ζ n).active])
    (D : Fin (2 * (stageN ζ (n + j)).E.length)) (hDnew : 2 * (stageN ζ n).E.length ≤ D.1)
    (hz : ((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot D).1 < 2 * (stageN ζ n).E.length)
    (hvD : (stageN ζ (n + j)).vt D.1 ∈ ssV (stageN ζ (n + j))) :
    (stageN ζ (n + j)).vt D.1 = ((stageN ζ n).edge (stageN ζ n).active).tail := by
  classical
  have hT := good_stageN ζ n
  have hS := good_stageN ζ (n + j)
  have hSS := sameStart_stageN ζ n j
  have hGS := glueSys_stage ζ n j
  set σ := (kmapCM (stageN ζ (n + j)) hS).rot with hσ
  set z := σ D with hzdef
  have hzD : ∀ i, (σ ^ i) z = (σ ^ (i + 1)) D := fun i => by
    rw [hzdef, ← Equiv.Perm.mul_apply, ← pow_succ]
  have hex : ∃ i, IsTop (stageN ζ n) ((σ ^ i) z).1 := by
    have hpos := orderOf_pos σ
    rcases hGS.old_orbit (y := z) hz (orderOf σ - 1) with ⟨i, -, hT'⟩ | hO
    · exact ⟨i, hT'⟩
    · exfalso
      rw [hzD, show orderOf σ - 1 + 1 = orderOf σ by omega, pow_orderOf_eq_one] at hO
      have : D.1 < 2 * (stageN ζ n).E.length := hO
      omega
  obtain ⟨j₀, htop⟩ := hex
  have hvt : ∀ i, (stageN ζ (n + j)).vt ((σ ^ i) D).1 = (stageN ζ (n + j)).vt D.1 := fun i =>
    (Good.vt_sameCycle hS (x := D) (y := (σ ^ i) D) ⟨(i : ℤ), by rw [zpow_natCast]⟩).symm
  have htoplt := IsTop.lt hT htop
  have hdS : ((σ ^ j₀) z).1 = 2 * (stageN ζ n).active := by
    apply top_at_ssV (j := j) hW htop
    rw [← hSS.vt_eq htoplt, hzD, hvt]
    exact hvD
  have hal := mem_L_lt hT (List.mem_cons_self (a := (stageN ζ n).active) (l := (stageN ζ n).UR))
  rw [← hvt (j₀ + 1), ← hzD, hdS, hSS.vt_eq hal, vt_fwd]

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc hg hq in
/-- **The chain rule in `A`.** -/
theorem chain_A
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    (hUL : ∀ L : ℕ, ∀ᶠ a in Filter.atBot,
      L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {j k0 e i0 : ℕ} (hK : k0 ≤ n + j)
    (hfzx : p41Fz (stageN (shiftSeq ξ 0) k0)
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (hbS : 2 * e < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) (n + j)).vt (2 * e)))
    (hhat : ∃ i, e = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) (heC : e ∈ PrimeEdges ξ n)
    (he0C : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) ∈ PrimeEdges ξ n)
    (he0S : 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) <
      2 * (stageN (shiftSeq ξ 0) (n + j)).E.length)
    (he0v : (stageN (shiftSeq ξ 0) (n + j)).vt (2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)) =
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (hq0S : hatEdgeId ξ n (q 0) < (stageN (shiftSeq ξ 0) (n + j)).E.length) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) (n + j))
      (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) (2 * e) y) :
    (y % 2 = 1 ∧ (∃ i, y / 2 = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) ∧
        y / 2 ∈ PrimeEdges ξ n) ∨ y = 2 * hatEdgeId ξ n (q 0) := by
  classical
  have hS := good_stageN (shiftSeq ξ 0) (n + j)
  have hW' : (stageN (shiftSeq ξ 0) n).UL = [(stageN (shiftSeq ξ 0) n).active] := hW
  set A := hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true with hAdef
  obtain ⟨m, path, hm, hp0, hpm, hstep, hmid⟩ :=
    stageNext_restrict (D := PrimeEdges ξ n ∪ A) (D' := A) Set.subset_union_right hy
  have hyA : y / 2 ∈ A := by obtain ⟨_, _, _, _, h, _⟩ := hy; exact h
  obtain ⟨ih, hih⟩ : ∃ i, y / 2 = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) := by
    obtain ⟨eh, heh, hde⟩ := hyA
    obtain ⟨i, rfl⟩ := sideEdges_active hg hq true eh heh
    exact ⟨i, hde.symm⟩
  -- the darts of the path are at the vertex of `2 * e`
  have hpv : ∀ i, i ≤ m → path i < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length ∧
      (stageN (shiftSeq ξ 0) (n + j)).vt (path i) = (stageN (shiftSeq ξ 0) (n + j)).vt (2 * e) := by
    intro i
    induction i with
    | zero => intro _; rw [hp0]; exact ⟨hbS, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨k, -, hr, hlt, -, -⟩ := hstep i (by omega)
      exact ⟨hlt, (rotIter_vt hS k _ h1 _ hr).2.trans h2⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hG := hstep m' (by omega)
  rw [hpm] at hG
  obtain ⟨hwS, hwv⟩ := hpv m' (by omega)
  rcases Nat.eq_zero_or_pos m' with h0 | hpos
  · -- the previous dart is the forward shared dart itself
    left
    rw [h0, hp0] at hG
    have hfzK := p41_fz_stageN (shiftSeq ξ 0) hK hfz
    let D : Fin (2 * (stageN (shiftSeq ξ 0) (n + j)).E.length) := ⟨2 * e, hbS⟩
    have ho : (2 * e) ∉ (stageN (shiftSeq ξ 0) (n + j)).outerCycle := by
      intro hout
      rcases mem_outerCycle_iff.1 hout with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
      · exact hfzK.2 (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩)
      · exact hfzK.2 (Or.inr (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩))
      · omega
      · omega
    obtain ⟨F, hF1, hF2⟩ := rot_face D ho
    have hdec : decide ((2 * e) % 2 = 1) = false := by simp
    rw [show D.1 = 2 * e from rfl, hdec, show 2 * e / 2 = e by omega] at hF1
    have hPF : PrimeFace ξ n F := by
      obtain ⟨f, hPf, s, hs⟩ := heC
      cases s with
      | false => rw [hF1] at hs; rw [Option.some.inj hs]; exact hPf
      | true =>
        obtain ⟨i, hi⟩ := hhat
        rw [hi] at hs
        exact absurd hPf (hat_right_not_prime hc hs)
    have hrotC : ((kmapCM (stageN (shiftSeq ξ 0) (n + j)) hS).rot D).1 / 2 ∈ PrimeEdges ξ n :=
      ⟨F, hPF, _, hF2⟩
    have hyr : y = ((kmapCM (stageN (shiftSeq ξ 0) (n + j)) hS).rot D).1 :=
      hG.unique (stageNext_rot hS D (Or.inl hrotC))
    refine ⟨?_, ⟨ih, hih⟩, by rw [hyr]; exact hrotC⟩
    by_contra hpar
    have hev : y % 2 = 0 := by omega
    rw [← hyr] at hF2
    have hdec2 : decide ((y ^^^ 1) % 2 = 1) = true := by
      obtain ⟨c, hc'⟩ : ∃ c, y = 2 * c := ⟨y / 2, by omega⟩
      rw [hc', xor1_even]; simp
    rw [hdec2, hih] at hF2
    exact hat_right_not_prime hc hF2 hPF
  · -- the previous dart is a dart of `C` only
    have hwA : path m' / 2 ∉ A := hmid m' hpos (by omega)
    have hwC : path m' / 2 ∈ PrimeEdges ξ n := by
      obtain ⟨_, _, _, _, h, _⟩ := hstep (m' - 1) (by omega)
      rw [show m' - 1 + 1 = m' by omega] at h
      exact h.resolve_right hwA
    have hfzw : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) (n + j)).vt (path m')) := by
      rw [hwv]; exact hfz
    obtain ⟨yc, hyc⟩ := stageNext_exists hS hwS hwC
    have key := beta_law_inC hc hg hq hW hJ hside hP hUL (i0 := i0) hK hfzx hwS hfzw hwC hwA he0C he0S
      he0v hq0S hyc
    by_cases hroot : yc = 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)
    · exact Or.inr (hG.unique (key.2 hroot))
    · left
      have hyy : y = yc := hG.unique (key.1 hroot)
      have hycC : yc / 2 ∈ PrimeEdges ξ n := by obtain ⟨_, _, _, _, h, _⟩ := hyc; exact h
      refine ⟨?_, ⟨ih, hih⟩, by rw [hyy]; exact hycC⟩
      by_contra hpar
      have hev : y % 2 = 0 := by omega
      have hy2 : yc = 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) ih) := by
        rw [← hih, ← hyy]; omega
      by_cases hLL : ∃ a ∈ (stageN (shiftSeq ξ 0) (n + j)).LL, path m' = 2 * a + 1
      swap
      · exact (beta_law_inC_inner hc hg hq hW hJ hside (i0 := ih) hK hwS hfzw hwC hwA
          (fun a ha h => hLL ⟨a, ha, h⟩) hyc).2 hy2
      obtain ⟨a, ha, hwa⟩ := hLL
      have haS : 2 * a + 1 < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := hwa ▸ hwS
      rcases ll_rev_succ hK ha haS (hwa ▸ hfzw) with hzold | ⟨a', ha', hnew, hza⟩
      · -- the wrap: the vertex is the root vertex, and the root of `C` is the only shared dart there
        have hanew : (stageN (shiftSeq ξ 0) n).E.length ≤ a := by
          by_contra hcon
          obtain ⟨f, hPf, s, hs⟩ := (show a ∈ PrimeEdges ξ n by
            have : path m' / 2 = a := by omega
            rw [← this]; exact hwC)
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
        have hvx := wrap_vertex hW' ⟨2 * a + 1, haS⟩ (by show _ ≤ 2 * a + 1; omega) hzold (by
          show (stageN (shiftSeq ξ 0) (n + j)).vt (2 * a + 1) ∈ _
          rw [vt_bwd]; exact (hS.inv.src_ll a ha).2)
        have hvy : (stageN (shiftSeq ξ 0) (n + j)).vt yc =
            ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail := by
          obtain ⟨k, -, hr, -, -, -⟩ := hyc
          rw [(rotIter_vt hS k _ hwS _ hr).2, hwa]
          exact hvx
        have hlt1 : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) ih) <
            (stageN (shiftSeq ξ 0) (n + j)).E.length := by
          obtain ⟨_, _, _, hlt, _, _⟩ := hyc
          omega
        have ht : edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) ih)) false =
            edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)) false := by
          rw [edgeEnd_tail_eq _ hlt1, edgeEnd_tail_eq _ (show _ < (stageN (shiftSeq ξ 0) (n + j)).E.length by omega),
            ← vt_fwd, ← vt_fwd, ← hy2, hvy, he0v]
        have := beta_out_unique hc (by rw [← hih, hyy]; exact hycC) he0C ht
        exact hroot (by rw [hy2, this])
      · have hzC : (2 * a') / 2 ∈ PrimeEdges ξ n := by
          rw [show 2 * a' / 2 = a' by omega]; exact new_ll_prime hc hUL ha' hnew
        have hyz : yc = 2 * a' := by
          have := stageNext_rot hS ⟨2 * a + 1, haS⟩ (Q := PrimeEdges ξ n) (by rw [hza]; exact hzC)
          rw [hza] at this
          exact (hwa ▸ hyc).unique this
        have hact : IsActiveEdge (shiftSeq ξ 0) a' := by
          have : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) ih) = a' := by omega
          rw [← this, hatEdgeId_lam]; exact ⟨_, rfl⟩
        exact ll_not_active ha' hact

end BipolarBusemann.Internal.Section4

end
