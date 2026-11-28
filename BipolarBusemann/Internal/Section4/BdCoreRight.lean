module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdCoreLeft
public import BipolarBusemann.Internal.LocalLimit.PropsInOut

/-!
# N1, right selector (packet BD-CORE)

The right selector is not local: the corner to the right of a present out-dart may be external in the
half-plane stage `s` although the plane stage `S` has more darts there.  The first-return clause
`EmbV.rot_firstRet` shows that this cannot happen to the right of an out-dart whose image is not the
`S`-rightmost one, provided the `S`-rightmost out-dart is itself an image (this is the hypothesis `m ≤ t`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.PropsInOut

theorem bd_presentFwd_lt {s : KState} {d : ℕ} (h : s.presentFwd d = true) : d < 2 * s.E.length := by
  by_contra hlt
  have : s.E[d / 2]? = none := List.getElem?_eq_none (by omega)
  simp [presentFwd, this] at h

theorem bd_leftNb_dom {S : KState} (hS : Good S) {a b : ℕ} (h : S.leftNb a = some b) :
    a < 2 * S.E.length := by
  unfold leftNb phiInv? at h
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp (Option.map_eq_some_iff.mp h).choose_spec.1
  have hmem := List.mem_of_find?_eq_some hc
  have hin := List.find?_some hc
  simp only [decide_eq_true_eq] at hin
  exact CycPart.lt_of_cyc hS.perm hmem hin

theorem rightOut_eq_some_dart' {s : KState} {v e : ℕ} (h : s.rightOut v = some e) :
    ∃ d, (s.outDarts v).filter s.isRightOut = [d] ∧ d / 2 = e := by
  unfold KState.rightOut at h
  rcases hl : (s.outDarts v).filter s.isRightOut with _ | ⟨d, _ | ⟨d', l⟩⟩
  · rw [hl] at h; simp at h
  · rw [hl] at h
    simp only [Option.some.injEq] at h
    exact ⟨d, rfl, h⟩
  · rw [hl] at h; simp at h

/-- In a stage, a present out-dart which is not rightmost has a present out-dart as right neighbour. -/
theorem bd_right_step {S : KState} (hS : Good S) {u X : ℕ} (hX : X < 2 * S.E.length)
    (hvX : S.vt X = u) (hpX : S.presentFwd X = true) (hnr : S.isRightOut X = false) :
    ∃ Y, S.rightNb X = some Y ∧ S.presentFwd Y = true ∧ S.vt Y = u := by
  have h1 := phi?_eq hS ⟨X ^^^ 1, xor1_lt hX⟩
  set Y := (phiOf hS ⟨X ^^^ 1, xor1_lt hX⟩).1 with hY
  have hrn : S.rightNb X = some Y := by unfold rightNb; exact h1
  have hvY : S.vt Y = u := by
    rw [hY, Good.vt_phi hS ⟨X ^^^ 1, xor1_lt hX⟩]
    have := vt_xor1 S (X ^^^ 1)
    rw [xor1_xor1] at this
    rw [← hvX, this]
  refine ⟨Y, hrn, ?_, hvY⟩
  cases hpY : S.presentFwd Y
  · exfalso
    simp [KState.isRightOut, hrn, hpX, hpY] at hnr
  · rfl

theorem bd_rightNb_of_leftNb {S : KState} (hS : Good S) {a b : ℕ} (ha : a < 2 * S.E.length)
    (h : S.leftNb a = some b) : S.rightNb b = some a := by
  obtain ⟨-, hphi⟩ := phi_of_leftNb hS ha h
  unfold rightNb
  exact hphi

/-- **Right-corner lemma.**  Let `x` be an even dart of `s` at `v` whose image is a present, non-rightmost
out-dart at the interior vertex `ψ v` of `S`, and suppose the rightmost out-dart of `S` is an image.  Then the
right neighbour `w` of `x` in `s` is an even dart with present image, and the corner right of `x` is
not external. -/
theorem bd_rc {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (hq : QExtra s)
    (hV : EmbV s S π ψ) {v x : ℕ} (hIv : IntV S (ψ v)) (hx : x < 2 * s.E.length) (hvx : s.vt x = v)
    (hpx : S.presentFwd (pD π x) = true) (hnr : S.isRightOut (pD π x) = false)
    (hR : ∀ z, S.presentFwd z = true → S.vt z = ψ v → S.isRightOut z = true →
      ∃ u, u < 2 * s.E.length ∧ z = pD π u) :
    ∃ w, s.rightNb x = some w ∧ w < 2 * s.E.length ∧ s.vt w = v ∧ w % 2 = 0 ∧
      s.leftNb w = some x ∧ S.presentFwd (pD π w) = true ∧ (x ^^^ 1) ∉ s.outerCycle := by
  have hL := hV.emb.loc
  have h1 := phi?_eq hs ⟨x ^^^ 1, xor1_lt hx⟩
  set w := (phiOf hs ⟨x ^^^ 1, xor1_lt hx⟩).1 with hw
  have hwlt : w < 2 * s.E.length := (phiOf hs ⟨x ^^^ 1, xor1_lt hx⟩).2
  have hrn : s.rightNb x = some w := by unfold rightNb; exact h1
  have hvw : s.vt w = v := by
    rw [hw, Good.vt_phi hs ⟨x ^^^ 1, xor1_lt hx⟩]
    have := vt_xor1 s (x ^^^ 1)
    rw [xor1_xor1] at this
    rw [← hvx, this]
  have hlw : s.leftNb w = some x := by
    have := leftNb_of_phi hs (xor1_lt hx) h1
    rwa [xor1_xor1] at this
  obtain ⟨m, hm0, hmeq, hmin⟩ := EmbV.rot_firstRet hs hS hq hV hwlt
  rw [hlw] at hmeq
  simp only [Option.map_some] at hmeq
  have hdesc : ∀ j, j ≤ m → ∃ z, S.rotIter? (m - j) (pD π w) = some z ∧
      S.presentFwd z = true ∧ S.vt z = ψ v := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨pD π x, by simpa using hmeq, hpx, by rw [vt_pD hL hx, hvx]⟩
    | succ j ih =>
      intro hj
      obtain ⟨z, hz, hpz, hvz⟩ := ih (by omega)
      have hzlt := bd_presentFwd_lt hpz
      have hnrz : S.isRightOut z = false := by
        by_contra hcon
        have hcon' : S.isRightOut z = true := by simpa using hcon
        obtain ⟨u, hu, hzu⟩ := hR z hpz hvz hcon'
        by_cases hj0 : j = 0
        · subst hj0
          have : z = pD π x := by
            have := hz; simp only [Nat.sub_zero] at this
            rw [hmeq] at this; exact (Option.some.inj this).symm
          rw [this] at hcon'
          rw [hcon'] at hnr; exact absurd hnr (by simp)
        · exact hmin (m - j) (by omega) (by omega) z hz u hu hzu
      obtain ⟨Y, hY, hpY, hvY⟩ := bd_right_step hS hzlt hvz hpz hnrz
      have hm' : m - j = (m - (j + 1)) + 1 := by omega
      rw [hm'] at hz
      simp only [KState.rotIter?] at hz
      obtain ⟨z', hz', hlz⟩ := Option.bind_eq_some_iff.mp hz
      have hz'lt : z' < 2 * S.E.length := bd_leftNb_dom hS hlz
      have hrz := bd_rightNb_of_leftNb hS hz'lt hlz
      rw [hY] at hrz
      have hYz : Y = z' := Option.some.inj hrz
      subst hYz
      exact ⟨Y, hz', hpY, hvY⟩
  obtain ⟨z, hz, hpz, hvz⟩ := hdesc m le_rfl
  simp only [Nat.sub_self, KState.rotIter?, Option.some.injEq] at hz
  subst hz
  have hwev : w % 2 = 0 := by
    have := ((presentFwd_iff (pD_lt hL.lt hwlt)).1 hpz).1
    rwa [pD_mod] at this
  refine ⟨w, hrn, hwlt, hvw, hwev, hlw, hpz, fun hout => ?_⟩
  have hphi : s.phi? (x ^^^ 1) = some w := h1.trans (by rw [hw])
  exact bd_even_not_outer hV hIv hwlt hwev hvw (bd_phi_outer hs hout hphi)

theorem bd_isRightOut_of_pD {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (hV : EmbV s S π ψ) {v d : ℕ} (hIv : IntV S (ψ v)) (hd : d < 2 * s.E.length) (hvd : s.vt d = v)
    (hpf : s.presentFwd d = true) (hS' : S.isRightOut (pD π d) = true) : s.isRightOut d = true := by
  have hL := hV.emb.loc
  by_cases hout : (d ^^^ 1) ∈ s.outerCycle
  · simp [KState.isRightOut, hpf, hout]
  · have hd1 : d ^^^ 1 < 2 * s.E.length := xor1_lt hd
    obtain ⟨-, -, hphi, -⟩ := Loc.phi_transport hs hS hL hd1 hout
    have e1 := phi?_eq hs ⟨d ^^^ 1, hd1⟩
    set n := (phiOf hs ⟨d ^^^ 1, hd1⟩).1 with hn
    have hnlt : n < 2 * s.E.length := (phiOf hs ⟨d ^^^ 1, hd1⟩).2
    have hrnS : S.rightNb (pD π d) = some (pD π n) := by
      unfold rightNb
      rw [← pD_xor1, hphi, e1]; rfl
    have hrn : s.rightNb d = some n := by unfold rightNb; exact e1
    have hvdS : S.vt (pD π d) = ψ v := by rw [vt_pD hL hd, hvd]
    have hnoS : (pD π d ^^^ 1) ∉ S.outerCycle := hIv.xor1_not_outer hS hvdS
    have hS2 : S.presentFwd (pD π d) = true ∧
        (pD π n = pD π d ∨ S.presentFwd (pD π n) = false) := by
      unfold KState.isRightOut at hS'
      rw [hrnS] at hS'
      simpa [decide_eq_false hnoS] using hS'
    unfold KState.isRightOut
    rw [hrn]
    simp only [hpf, Bool.true_and, decide_eq_false hout, Bool.false_or]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at ⊢
    rcases hS2.2 with h | h
    · exact Or.inl (bd_pD_inj hV hnlt hd h)
    · right
      by_contra hcon
      have hpn : s.presentFwd n = true := by simpa using hcon
      have hpr := ((presentFwd_iff hnlt).1 hpn).2
      rw [presentFwd_pD hL hnlt hpr, hpn] at h
      exact absurd h (by simp)

/-- The stage statement: for all large stages the rightmost out-edge at `v` is `λ_{t-m}`. -/
theorem bd_rightOut_stage {ξ : ℤ → Step} (hV : VertexExh ξ) {m : ℤ} {i : ℕ} {σ : Bool} {t : ℤ}
    (hp : rightOutPlane ξ (m + (i : ℤ)) σ = some t) (hmt : m ≤ t) :
    ∃ K0 : ℕ, ∀ K, K0 ≤ K →
      (stageN (shiftSeq ξ m) K).rightOut (endId (shiftSeq ξ m) i σ) =
        some (lamId (shiftSeq ξ m) (t - m).toNat) := by
  obtain ⟨ζ', δ, K0, hK⟩ := bd_plane_setup hV (f := KState.rightOut) (Or.inr rfl) hp hmt
  refine ⟨K0, fun K hK0 => ?_⟩
  obtain ⟨hKi, π, ψ, hV', hvlt, hIv, j, hjK, hjt, hsel⟩ := hK K hK0
  set ζ := shiftSeq ξ m
  set v := endId ζ i σ with hvdef
  have hs := good_stageN ζ K
  have hS := good_stageN ζ' (δ + K)
  have hq : QExtra (stageN ζ K) := qExtra_stageN ζ K
  have hL : Loc (stageN ζ K) (stageN ζ' (δ + K)) π ψ := hV'.emb.loc
  have hjt' : (t - m).toNat = j := by omega
  rw [hjt']
  obtain ⟨dS, hdSf, hdSe⟩ := rightOut_eq_some_dart' hsel
  have he1lt : lamId ζ j < (stageN ζ K).E.length := lamId_lt_ext ζ hjK
  set e1 := lamId ζ j with he1
  have hd1lt : 2 * e1 < 2 * (stageN ζ K).E.length := by omega
  have hpres1 : ((stageN ζ K).edge e1).missing = false :=
    stageN_present ζ hjK (lamId_lt ζ j) (lamId_present ζ j)
  have hpf1 : (stageN ζ K).presentFwd (2 * e1) = true := by
    rw [presentFwd_iff hd1lt]; refine ⟨by omega, ?_⟩
    have : 2 * e1 / 2 = e1 := by omega
    rw [this]; exact hpres1
  have hdSmem : dS ∈ ((stageN ζ' (δ + K)).outDarts (ψ v)).filter
      (stageN ζ' (δ + K)).isRightOut := by
    rw [hdSf]; simp
  rw [List.mem_filter] at hdSmem
  obtain ⟨hdSout, hdSright⟩ := hdSmem
  obtain ⟨hdSlt, hdSpf, hdSvt⟩ := mem_outDarts.mp hdSout
  have hdSev : dS % 2 = 0 := ((presentFwd_iff hdSlt).1 hdSpf).1
  have hdS1 : pD π (2 * e1) = dS := by
    rw [pD_fwd]; omega
  have hvt1 : (stageN ζ K).vt (2 * e1) = v := by
    have h1 := vt_pD hL hd1lt
    rw [hdS1, hdSvt] at h1
    have hv1 : (stageN ζ K).vt (2 * e1) < (stageN ζ K).nv := by
      rw [vt_fwd]; exact ((good_stageN ζ K).inv.wf.edge_lt he1lt).1
    exact hV'.inj _ _ hv1 hvlt h1.symm
  have hright1 : (stageN ζ K).isRightOut (2 * e1) = true :=
    bd_isRightOut_of_pD hs hS hV' hIv hd1lt hvt1 hpf1 (by rw [hdS1]; exact hdSright)
  -- uniqueness of the selected dart in the plane stage
  have hfS : ∀ z, (stageN ζ' (δ + K)).presentFwd z = true → (stageN ζ' (δ + K)).vt z = ψ v →
      (stageN ζ' (δ + K)).isRightOut z = true → z = dS := by
    intro z hz hvz hr
    have : z ∈ ((stageN ζ' (δ + K)).outDarts (ψ v)).filter (stageN ζ' (δ + K)).isRightOut := by
      rw [List.mem_filter]
      exact ⟨mem_outDarts.mpr ⟨bd_presentFwd_lt hz, hz, hvz⟩, hr⟩
    rw [hdSf] at this
    simpa using this
  have hR : ∀ z, (stageN ζ' (δ + K)).presentFwd z = true → (stageN ζ' (δ + K)).vt z = ψ v →
      (stageN ζ' (δ + K)).isRightOut z = true →
      ∃ u, u < 2 * (stageN ζ K).E.length ∧ z = pD π u :=
    fun z hz hvz hr => ⟨2 * e1, hd1lt, by rw [hdS1]; exact hfS z hz hvz hr⟩
  unfold KState.rightOut
  have hfil : ((stageN ζ K).outDarts v).filter (stageN ζ K).isRightOut = [2 * e1] := by
    have hnd : (((stageN ζ K).outDarts v).filter (stageN ζ K).isRightOut).Nodup :=
      (outDarts_nodup _ v).filter _
    refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)).2 ?_)
    intro x
    simp only [List.mem_singleton]
    constructor
    swap
    · rintro rfl
      rw [List.mem_filter]; exact ⟨mem_outDarts.mpr ⟨hd1lt, hpf1, hvt1⟩, hright1⟩
    · intro hx
      rw [List.mem_filter] at hx
      obtain ⟨hxo, hxr⟩ := hx
      obtain ⟨hxlt, hxpf, hxvt⟩ := mem_outDarts.mp hxo
      by_contra hne
      have hxev : x % 2 = 0 := ((presentFwd_iff hxlt).1 hxpf).1
      have hxpr := ((presentFwd_iff hxlt).1 hxpf).2
      have hpxS : (stageN ζ' (δ + K)).presentFwd (pD π x) = true := by
        rw [presentFwd_pD hL hxlt hxpr]; exact hxpf
      have hvxS : (stageN ζ' (δ + K)).vt (pD π x) = ψ v := by rw [vt_pD hL hxlt, hxvt]
      have hnrx : (stageN ζ' (δ + K)).isRightOut (pD π x) = false := by
        by_contra hcon
        have := hfS _ hpxS hvxS (by simpa using hcon)
        exact hne (bd_pD_inj hV' hxlt hd1lt (by rw [this, hdS1]))
      obtain ⟨w, hrw, hwlt, hvw, hwev, hlw, hpw, hxo1⟩ :=
        bd_rc hs hS hq hV' hIv hxlt hxvt hpxS hnrx hR
      -- the right neighbour is present
      have hpfw : (stageN ζ K).presentFwd w = true := by
        by_contra hcon
        have hm : ((stageN ζ K).edge (w / 2)).missing = true := by
          by_contra hm0
          exact hcon ((presentFwd_iff hwlt).2 ⟨hwev, by simpa using hm0⟩)
        rcases hs.geo.miss (w / 2) (by omega) hm with hU | hLL
        · exact bd_even_not_outer hV' hIv hwlt hwev hvw
            (mem_outerCycle_iff.2 (Or.inr (Or.inl ⟨w / 2, hU, by omega⟩)))
        · have hw1 : (w ^^^ 1) ∈ (stageN ζ K).outerCycle :=
            mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inr ⟨w / 2, hLL, by
              rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
              · rw [xor1_even]; omega
              · omega⟩)))
          have hvwS : (stageN ζ' (δ + K)).vt (pD π w) = ψ v := by rw [vt_pD hL hwlt, hvw]
          have hnrw : (stageN ζ' (δ + K)).isRightOut (pD π w) = false := by
            by_contra hcon2
            have := hfS _ hpw hvwS (by simpa using hcon2)
            have hwd : w = 2 * e1 := bd_pD_inj hV' hwlt hd1lt (by rw [this, hdS1])
            exact hcon (by rw [hwd]; exact hpf1)
          obtain ⟨-, -, -, -, -, -, -, hno⟩ := bd_rc hs hS hq hV' hIv hwlt hvw hpw hnrw hR
          exact hno hw1
      -- the right neighbour is not x itself
      have hwx : w ≠ x := by
        intro hwx
        subst hwx
        have hxfix : (stageN ζ K).leftNb w = some w := hlw
        have e1' := leftNb_eq_rot hs ⟨w, hxlt⟩
        rw [hxfix] at e1'
        have hfix : (kmapCM (stageN ζ K) hs).rot ⟨w, hxlt⟩ = ⟨w, hxlt⟩ :=
          Fin.ext (Option.some.inj e1').symm
        have hsame := (Good.vt_eq_iff hs (x := ⟨w, hxlt⟩) (y := ⟨2 * e1, hd1lt⟩)).1
          (by simp only; rw [hxvt, hvt1])
        obtain ⟨k, hk⟩ := hsame.exists_pow_eq'
        have := Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix k
        rw [this] at hk
        exact hne (by have h := congrArg Fin.val hk.2; simp only at h; omega)
      have hsr := hxr
      unfold KState.isRightOut at hsr
      rw [hrw] at hsr
      simp only [hxpf, Bool.true_and, decide_eq_false hxo1, Bool.false_or, Bool.or_eq_true,
        beq_iff_eq, Bool.not_eq_true'] at hsr
      rcases hsr with h | h
      · exact hwx h
      · rw [hpfw] at h; exact absurd h (by simp)
  rw [hfil]
  simp only
  congr 1
  omega

theorem rightOut_half_plane_nodef {ξ : ℤ → Step} (_hO : OscZ ξ) (hV : VertexExh ξ) {m : ℤ} {i : ℕ}
    {σ : Bool} {t : ℤ} (hp : rightOutPlane ξ (m + (i : ℤ)) σ = some t) (hmt : m ≤ t) :
    rightOutHalf (shiftSeq ξ m) (endId (shiftSeq ξ m) i σ) =
      some (lamId (shiftSeq ξ m) (t - m).toNat) := by
  obtain ⟨K0, hK⟩ := bd_rightOut_stage hV hp hmt
  unfold rightOutHalf
  apply BipolarBusemann.Internal.Quadrant.evLim_eq_some
  rw [Filter.eventually_atTop]
  exact ⟨K0, hK⟩

end BipolarBusemann.Internal.Section4

end
