module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneRotHat
public import BipolarBusemann.Internal.Section4.PlaneSubInterior
public import BipolarBusemann.Internal.Infinite.PlaneConst
public import BipolarBusemann.Internal.Section4.Lemma413Beta
public import BipolarBusemann.Internal.Section4.BetaMain
public import BipolarBusemann.Internal.Section4.HalfPlaneEdge

/-!
# The leftmost out-edge at a vertex of `M_{n,∞}` is the plane leftmost out-edge (packet BH3)

`leftOut_half_plane`: let `v = endId ζ i σ` be a vertex of the half-plane map `M_{n,∞}` (`ζ = shiftSeq ξ n`) at which
`leftOutHalf` is defined, and suppose the plane leftmost out-edge at the point `(n + i, σ)` has time `t ≥ n`.
Then the half-plane leftmost edge is `λ_{t-n}`.  The proof uses a large plane stage in which the vertex is
interior (`VertexExh`) and the embedding of the half-plane stage: the plane leftmost dart is the image of a dart
of `s`, which is `isLeftOut` in `s` (at an outer-cycle dart by definition, otherwise by transport of the
rotation), and the half-plane leftmost dart is unique.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust

theorem leftOut_eq_some_dart {s : KState} {v e : ℕ} (h : s.leftOut v = some e) :
    ∃ d, (s.outDarts v).filter s.isLeftOut = [d] ∧ d / 2 = e := by
  unfold KState.leftOut at h
  rcases hl : (s.outDarts v).filter s.isLeftOut with _ | ⟨d, _ | ⟨d', l⟩⟩
  · rw [hl] at h; simp at h
  · rw [hl] at h
    simp only [Option.some.injEq] at h
    exact ⟨d, rfl, h⟩
  · rw [hl] at h; simp at h

theorem endId_embV {ζ ζ' : ℕ → Step} {δ K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ K) (stageN ζ' (δ + K)) π ψ) (hlam : ∀ t ≤ K, π (lamId ζ t) = lamId ζ' (δ + t))
    {i : ℕ} (hi : i ≤ K) (σ : Bool) :
    endId ζ' (δ + i) σ = ψ (endId ζ i σ) ∧ endId ζ i σ < (stageN ζ K).nv := by
  have hlt' : lamId ζ i < (stageN ζ K).E.length := lamId_lt_ext ζ hi
  have hwf := (good_stageN ζ K).inv.wf
  have hvl := hwf.edge_lt hlt'
  rw [endId_eq_edge_ends ζ' (show δ + i ≤ δ + K by omega) σ, endId_eq_edge_ends ζ hi σ, ← hlam i hi]
  cases σ
  · simp only [Bool.false_eq_true, ite_false]
    exact ⟨hV.emb.tail _ hlt', hvl.1⟩
  · simp only [ite_true]
    exact ⟨hV.emb.head _ hlt', hvl.2⟩

theorem leftOut_half_plane {ξ : ℤ → Step} (hV : VertexExh ξ) {n : ℤ} {i : ℕ} {σ : Bool} {t : ℤ} {eh : ℕ}
    (hh : leftOutHalf (shiftSeq ξ n) (endId (shiftSeq ξ n) i σ) = some eh)
    (hp : leftOutPlane ξ (n + (i : ℤ)) σ = some t) (hnt : n ≤ t) :
    eh = lamId (shiftSeq ξ n) (t - n).toNat := by
  classical
  obtain ⟨A, B, hAB⟩ := exists_int_point hV (n + (i : ℤ)) σ
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 (evLim_some_ev hh)
  set ζ := shiftSeq ξ n with hζdef
  set a : ℤ := min A n with hadef
  have ha : a ≤ n := min_le_right _ _
  set ζ' := shiftSeq ξ a with hζ'def
  set δ := (n - a).toNat with hδdef
  have hδ : ((δ : ℕ) : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
  set K : ℕ := max (max K1 i) (B - n).toNat with hKdef
  have hKi : i ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKK1 : K1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKB : B - n ≤ (K : ℤ) := by
    have : (B - n).toNat ≤ K := le_max_right _ _
    have h2 : B - n ≤ ((B - n).toNat : ℤ) := Int.self_le_toNat _
    omega
  have hζ : ∀ m, ζ' (δ + m) = ζ m := fun m => shiftSeq_shift ξ ha m
  have hint : IntV (stage ξ a (δ + K)) (endId (shiftSeq ξ a) ((n + (i : ℤ)) - a).toNat σ) :=
    hAB a (δ + K) (min_le_left _ _) (by push_cast; omega)
  have hidx : ((n + (i : ℤ)) - a).toNat = δ + i := by omega
  rw [hidx] at hint
  have hpl := leftOutPlane_eq_of_interior ξ (n + (i : ℤ)) σ (a₀ := a) (k₀ := δ + K) (by omega)
    (by omega) (by rw [hidx]; exact hint)
  rw [hp] at hpl
  unfold selTime at hpl
  rw [hidx] at hpl
  obtain ⟨eS, hS1, hS2⟩ := Option.bind_eq_some_iff.mp hpl.symm
  obtain ⟨iS, hiSK, hiSl, htS⟩ := planeEdgeTime_eq_some (ξ := ξ) (a := a) (k := δ + K) (e := eS)
    (t := t) hS2
  obtain ⟨π, ψ, hV', hlam⟩ := EmbV.run (ζ := ζ) (ζ' := ζ') δ hζ K
  have hs := good_stageN ζ K
  have hS := good_stageN ζ' (δ + K)
  have hL : Loc (stageN ζ K) (stageN ζ' (δ + K)) π ψ := hV'.emb.loc
  obtain ⟨hend, hendlt⟩ := endId_embV hV' hlam hKi σ
  set v := endId ζ i σ with hvdef
  -- the stage leftmost dart
  have hS1' : (stageN ζ' (δ + K)).leftOut (ψ v) = some eS := by rw [← hend]; exact hS1
  obtain ⟨dS, hdSf, hdSe⟩ := leftOut_eq_some_dart hS1'
  have hdSmem : dS ∈ ((stageN ζ' (δ + K)).outDarts (ψ v)).filter (stageN ζ' (δ + K)).isLeftOut := by
    rw [hdSf]; simp
  rw [List.mem_filter] at hdSmem
  obtain ⟨hdSout, hdSleft⟩ := hdSmem
  obtain ⟨hdSlt, hdSpf, hdSvt⟩ := mem_outDarts.mp hdSout
  have hdSeven : dS % 2 = 0 := ((presentFwd_iff hdSlt).1 hdSpf).1
  -- time bookkeeping
  have hiSδ : δ ≤ iS := by omega
  obtain ⟨j, rfl⟩ : ∃ j, iS = δ + j := ⟨iS - δ, by omega⟩
  have hjK : j ≤ K := by omega
  have htj : t - n = (j : ℤ) := by omega
  set e1 := lamId ζ j with he1
  have he1lt : e1 < (stageN ζ K).E.length := lamId_lt_ext ζ hjK
  have hπe1 : π e1 = eS := by rw [he1, hlam j hjK, hiSl]
  have hd1 : pD π (2 * e1) = dS := by rw [pD_fwd, hπe1]; omega
  have hd1lt : 2 * e1 < 2 * (stageN ζ K).E.length := by omega
  have hvt1 : (stageN ζ K).vt (2 * e1) = v := by
    have h1 := vt_pD hL hd1lt
    rw [hd1, hdSvt] at h1
    have hv1 : (stageN ζ K).vt (2 * e1) < (stageN ζ K).nv := by
      rw [vt_fwd]; exact ((good_stageN ζ K).inv.wf.edge_lt he1lt).1
    exact hV'.inj _ _ hv1 hendlt h1.symm
  have hpres1 : ((stageN ζ K).edge e1).missing = false :=
    stageN_present ζ hjK (lamId_lt ζ j) (lamId_present ζ j)
  have hpf1 : (stageN ζ K).presentFwd (2 * e1) = true := by
    rw [presentFwd_iff hd1lt]; refine ⟨by omega, ?_⟩
    have : 2 * e1 / 2 = e1 := by omega
    rw [this]; exact hpres1
  have hleft1 : (stageN ζ K).isLeftOut (2 * e1) = true := by
    unfold KState.isLeftOut
    rw [hpf1]
    simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hout : 2 * e1 ∈ (stageN ζ K).outerCycle
    · exact Or.inl hout
    · right
      have hSout : dS ∉ (stageN ζ' (δ + K)).outerCycle := fun hmem => hint dS hmem (hdSvt.trans hend.symm)
      have htr := leftNb_transport hs hS hL hd1lt hout
      rw [hd1] at htr
      have hleftS : ((stageN ζ' (δ + K)).isLeftOut dS) = true := hdSleft
      unfold KState.isLeftOut at hleftS
      have hpfS := hdSpf
      rw [hpfS] at hleftS
      simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hleftS
      rcases hleftS with h' | h'
      · exact absurd h' hSout
      · obtain ⟨y, hy⟩ : ∃ y, (stageN ζ K).leftNb (2 * e1) = some y := by
          have := leftNb_eq_rot hs ⟨2 * e1, hd1lt⟩
          exact ⟨_, this⟩
        have hylt := leftNb_lt hs hd1lt hy
        rw [hy] at htr ⊢
        simp only [Option.map_some] at htr
        rw [htr] at h'
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h' ⊢
        rcases h' with h' | h'
        · left
          have : y = 2 * e1 := by
            have h3 : pD π y = pD π (2 * e1) := by rw [h', hd1]
            have h4 := pD_mod π y
            have h5 := pD_mod π (2 * e1)
            have h6 := pD_div π y
            have h7 := pD_div π (2 * e1)
            have h8 : π (y / 2) = π (2 * e1 / 2) := by rw [← h6, ← h7, h3]
            have h9 := hV'.einj _ _ (by omega) (by omega) h8
            rw [h3] at h4
            omega
          exact this
        · right
          by_contra hpy
          have hpy' : (stageN ζ K).presentFwd y = true := by simpa using hpy
          obtain ⟨hy2, hy3⟩ := (presentFwd_iff hylt).1 hpy'
          have hlt := hV'.emb.lt (y / 2) (by omega)
          have : (stageN ζ' (δ + K)).presentFwd (pD π y) = true := by
            rw [presentFwd_iff (pD_lt hV'.emb.lt hylt)]
            refine ⟨by rw [pD_mod]; exact hy2, ?_⟩
            rw [pD_div]; exact hV'.emb.pres _ (by omega) hy3
          simp [this] at h'
  have hmem1 : 2 * e1 ∈ ((stageN ζ K).outDarts v).filter (stageN ζ K).isLeftOut := by
    rw [List.mem_filter]
    exact ⟨mem_outDarts.mpr ⟨hd1lt, hpf1, hvt1⟩, hleft1⟩
  obtain ⟨dh, hdhf, hdhe⟩ := leftOut_eq_some_dart (hK1 K hKK1)
  rw [hdhf] at hmem1
  simp only [List.mem_singleton] at hmem1
  have : eh = e1 := by rw [← hdhe, ← hmem1]; omega
  rw [this, he1, htj]
  simp

theorem bvtx_zero_eq {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) : bvtx ζ 0 = endId ζ 0 false := by
  obtain ⟨z0, Z, A, Lb, -, hZ, ht, -, -⟩ := Zblk_spec hL 0
  have : bedge ζ 0 = z0 := by unfold bedge; simp only [bst]; rw [hZ]; rfl
  unfold bvtx
  rw [this]
  simp only [bst]
  rw [ht, NRk_zero]

theorem beta_half_plane_step {ξ : ℤ → Step} (hV : VertexExh ξ) {n : ℤ}
    (hG : ZlGoodSeq (shiftSeq ξ n)) (k i : ℕ) (σ : Bool) (t : ℤ)
    (hv : bvtx (shiftSeq ξ n) k = endId (shiftSeq ξ n) i σ)
    (hp : leftOutPlane ξ (n + (i : ℤ)) σ = some t) (hnt : n ≤ t) :
    bedge (shiftSeq ξ n) k = lamId (shiftSeq ξ n) (t - n).toNat ∧
      bvtx (shiftSeq ξ n) (k + 1) = endId (shiftSeq ξ n) (t - n).toNat true := by
  have hh : leftOutHalf (shiftSeq ξ n) (endId (shiftSeq ξ n) i σ) = some (bedge (shiftSeq ξ n) k) := by
    rw [← hv]; exact bedge_leftOut hG.1 k
  have hb := leftOut_half_plane hV hh hp hnt
  refine ⟨hb, ?_⟩
  have he := bedge_end hG.1 hG.2 k
  rw [hb, BipolarBusemann.edgeEnd_lamId] at he
  exact (Option.some.inj he).symm

/-- **The plane `β_n` is the half-plane `β_n`, edge by edge.** -/
theorem beta_half_plane {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) {n : ℤ}
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n)) :
    ∀ k : ℕ, ∃ t, betaV ξ n (Nat.succPNat k) = some t ∧ n ≤ t ∧
      bedge (shiftSeq ξ n) k = lamId (shiftSeq ξ n) (t - n).toNat ∧
      bvtx (shiftSeq ξ n) (k + 1) = endId (shiftSeq ξ n) (t - n).toNat true := by
  intro k
  induction k with
  | zero =>
    obtain ⟨t, ht⟩ := betaV_exists hV n (Nat.succPNat 0)
    have hnt := betaV_ge hO hV hA h213 0 t ht
    have hp : leftOutPlane ξ (n + ((0 : ℕ) : ℤ)) false = some t := by
      rw [betaV_zero] at ht; simpa using ht
    obtain ⟨h1, h2⟩ := beta_half_plane_step hV hG 0 0 false t (bvtx_zero_eq hG.1) hp hnt
    exact ⟨t, ht, hnt, h1, h2⟩
  | succ k ih =>
    obtain ⟨t0, ht0, hn0, hb0, hv0⟩ := ih
    obtain ⟨t, ht⟩ := betaV_exists hV n (Nat.succPNat (k + 1))
    have hnt := betaV_ge hO hV hA h213 (k + 1) t ht
    have hp : leftOutPlane ξ (n + (((t0 - n).toNat : ℕ) : ℤ)) true = some t := by
      have : n + (((t0 - n).toNat : ℕ) : ℤ) = t0 := by omega
      rw [this]
      rw [betaV_succ, ht0] at ht
      simpa using ht
    obtain ⟨h1, h2⟩ := beta_half_plane_step hV hG (k + 1) (t0 - n).toNat true t hv0 hp hnt
    exact ⟨t, ht, hnt, h1, h2⟩

/-- **Side-edge dictionary, the path part.**  The edges `λ_i` of the half-plane leftmost path `β_n` of `M_{n,∞}`
are the edges `λ_{n+i}` of the plane leftmost path `β_n`. -/
theorem lamId_mem_betaEdgesHalf_iff {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    {n : ℤ} (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n)) (i : ℕ) :
    lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n := by
  constructor
  · rintro ⟨k, hk⟩
    rw [leftPathHalf_bedge hG.1 hG.2 k] at hk
    obtain ⟨t, ht, hnt, hb, -⟩ := beta_half_plane hO hV hA h213 hG k
    have h1 := Option.some.inj hk
    rw [hb] at h1
    have h2 := lamId_inj (shiftSeq ξ n) h1
    refine ⟨Nat.succPNat k, ?_⟩
    have : t = n + (i : ℤ) := by omega
    rw [← this]; exact ht
  · rintro ⟨m, hm⟩
    obtain ⟨k, rfl⟩ := exists_succPNat m
    obtain ⟨t, ht, hnt, hb, -⟩ := beta_half_plane hO hV hA h213 hG k
    rw [ht] at hm
    have h1 := Option.some.inj hm
    refine ⟨k, ?_⟩
    rw [leftPathHalf_bedge hG.1 hG.2 k, hb]
    have : (t - n).toNat = i := by omega
    rw [this]

end BipolarBusemann.Internal.Section4

end
