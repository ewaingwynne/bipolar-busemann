module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdCoreSetup
public import BipolarBusemann.Internal.Quadrant.Persist

/-!
# N1, left selector (packet BD-CORE): the half-plane leftmost out-edge is the plane one

At a vertex whose image is interior in the plane stage `S`, every present out-dart `d` of the half-plane stage
`s` is off the outer cycle of `s`, and `S.isLeftOut (pD π d) = s.isLeftOut d` (`bd_isLeftOut_pD`).  Hence the
`s`-leftmost out-dart is the preimage of the `S`-leftmost out-dart, with no definedness hypothesis
(`leftOut_half_plane_nodef`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust

/-- Presence of the left neighbour is preserved by `pD` at a vertex whose image is interior. -/
theorem bd_pf_left {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (hV : EmbV s S π ψ)
    {v d y : ℕ} (hIv : IntV S (ψ v)) (hd : d < 2 * s.E.length) (hvd : s.vt d = v)
    (hno : d ∉ s.outerCycle) (hy : s.leftNb d = some y) (hvy : s.vt y = v) :
    S.presentFwd (pD π y) = s.presentFwd y := by
  have hL := hV.emb.loc
  have hylt := leftNb_lt hs hd hy
  by_cases hpr : (s.edge (y / 2)).missing = false
  · exact presentFwd_pD hL hylt hpr
  · have hm : (s.edge (y / 2)).missing = true := by simpa using hpr
    have hsf : s.presentFwd y = false := by
      cases h : s.presentFwd y
      · rfl
      · exact absurd ((presentFwd_iff hylt).1 h).2 hpr
    rw [hsf]
    by_contra hS'
    have hS'' : S.presentFwd (pD π y) = true := by simpa using hS'
    have hev : y % 2 = 0 := by
      have := ((presentFwd_iff (pD_lt hL.lt hylt)).1 hS'').1
      rwa [pD_mod] at this
    rcases hs.geo.miss (y / 2) (by omega) hm with hU | hLL
    · exact bd_even_not_outer hV hIv hylt hev hvy
        (mem_outerCycle_iff.2 (Or.inr (Or.inl ⟨y / 2, hU, by omega⟩)) |> fun h => h) |> fun h => h
    · have hy1 : (y ^^^ 1) ∈ s.outerCycle :=
        mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inr ⟨y / 2, hLL, by
          rcases Nat.even_or_odd' y with ⟨k, rfl | rfl⟩
          · rw [xor1_even]; omega
          · omega⟩)))
      obtain ⟨-, hphi⟩ := phi_of_leftNb hs hd hy
      exact hno (bd_phi_outer hs hy1 hphi)

theorem bd_isLeftOut_pD {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (hV : EmbV s S π ψ)
    {v d : ℕ} (hIv : IntV S (ψ v)) (hd : d < 2 * s.E.length) (hvd : s.vt d = v)
    (hpf : s.presentFwd d = true) : S.isLeftOut (pD π d) = s.isLeftOut d := by
  have hL := hV.emb.loc
  have hev : d % 2 = 0 := ((presentFwd_iff hd).1 hpf).1
  have hpr : (s.edge (d / 2)).missing = false := ((presentFwd_iff hd).1 hpf).2
  have hno := bd_even_not_outer hV hIv hd hev hvd
  obtain ⟨hlt, hnoS, -, -⟩ := Loc.phi_transport hs hS hL hd hno
  have hln := leftNb_transport hs hS hL hd hno
  have e1 := leftNb_eq_rot hs ⟨d, hd⟩
  set y := ((kmapCM s hs).rot ⟨d, hd⟩).1 with hydef
  have hylt : y < 2 * s.E.length := ((kmapCM s hs).rot ⟨d, hd⟩).2
  have hvy : s.vt y = v := by rw [hydef, rot_vt hs ⟨d, hd⟩]; exact hvd
  have hP1 := presentFwd_pD hL hd hpr
  have hP2 := bd_pf_left hs hS hV hIv hd hvd hno e1 hvy
  have hP3 : (pD π y == pD π d) = (y == d) := by
    by_cases hyd : y = d
    · simp [hyd]
    · have : pD π y ≠ pD π d := fun h => hyd (bd_pD_inj hV hylt hd h)
      simp [hyd, this]
  have hln' : S.leftNb (pD π d) = some (pD π y) := by rw [hln, e1]; rfl
  unfold KState.isLeftOut
  rw [e1, hln']
  simp only [hP1, hP2, hP3, decide_eq_false hno, decide_eq_false hnoS, Bool.false_or]

/-- Stage-level statement: for all large stages, the leftmost out-edge at `v` is `λ_{t-m}`. -/
theorem bd_leftOut_stage {ξ : ℤ → Step} (hV : VertexExh ξ) {m : ℤ} {i : ℕ} {σ : Bool} {t : ℤ}
    (hp : leftOutPlane ξ (m + (i : ℤ)) σ = some t) (hmt : m ≤ t) :
    ∃ K0 : ℕ, ∀ K, K0 ≤ K →
      (stageN (shiftSeq ξ m) K).leftOut (endId (shiftSeq ξ m) i σ) =
        some (lamId (shiftSeq ξ m) (t - m).toNat) := by
  obtain ⟨ζ', δ, K0, hK⟩ := bd_plane_setup hV (f := KState.leftOut) (Or.inl rfl) hp hmt
  refine ⟨K0, fun K hK0 => ?_⟩
  obtain ⟨hKi, π, ψ, hV', hvlt, hIv, j, hjK, hjt, hsel⟩ := hK K hK0
  set ζ := shiftSeq ξ m
  set v := endId ζ i σ with hvdef
  have hs := good_stageN ζ K
  have hS := good_stageN ζ' (δ + K)
  have hL : Loc (stageN ζ K) (stageN ζ' (δ + K)) π ψ := hV'.emb.loc
  have hjt' : (t - m).toNat = j := by omega
  rw [hjt']
  obtain ⟨dS, hdSf, hdSe⟩ := leftOut_eq_some_dart hsel
  have he1lt : lamId ζ j < (stageN ζ K).E.length := lamId_lt_ext ζ hjK
  set e1 := lamId ζ j with he1
  have hd1lt : 2 * e1 < 2 * (stageN ζ K).E.length := by omega
  have hpres1 : ((stageN ζ K).edge e1).missing = false :=
    stageN_present ζ hjK (lamId_lt ζ j) (lamId_present ζ j)
  have hpf1 : (stageN ζ K).presentFwd (2 * e1) = true := by
    rw [presentFwd_iff hd1lt]; refine ⟨by omega, ?_⟩
    have : 2 * e1 / 2 = e1 := by omega
    rw [this]; exact hpres1
  have hdSmem : dS ∈ ((stageN ζ' (δ + K)).outDarts (ψ v)).filter (stageN ζ' (δ + K)).isLeftOut := by
    rw [hdSf]; simp
  rw [List.mem_filter] at hdSmem
  obtain ⟨hdSout, hdSleft⟩ := hdSmem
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
  have hleft1 : (stageN ζ K).isLeftOut (2 * e1) = true := by
    rw [← bd_isLeftOut_pD hs hS hV' hIv hd1lt hvt1 hpf1, hdS1]; exact hdSleft
  unfold KState.leftOut
  have hfil : ((stageN ζ K).outDarts v).filter (stageN ζ K).isLeftOut = [2 * e1] := by
    have hnd : (((stageN ζ K).outDarts v).filter (stageN ζ K).isLeftOut).Nodup :=
      (outDarts_nodup _ v).filter _
    refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)).2 ?_)
    intro x
    simp only [List.mem_singleton]
    constructor
    swap
    · rintro rfl
      rw [List.mem_filter]; exact ⟨mem_outDarts.mpr ⟨hd1lt, hpf1, hvt1⟩, hleft1⟩
    · intro hx
      rw [List.mem_filter] at hx
      obtain ⟨hxo, hxl⟩ := hx
      obtain ⟨hxlt, hxpf, hxvt⟩ := mem_outDarts.mp hxo
      have hxS := bd_isLeftOut_pD hs hS hV' hIv hxlt hxvt hxpf
      have hxev : x % 2 = 0 := ((presentFwd_iff hxlt).1 hxpf).1
      have hxpr := ((presentFwd_iff hxlt).1 hxpf).2
      have : pD π x ∈ ((stageN ζ' (δ + K)).outDarts (ψ v)).filter (stageN ζ' (δ + K)).isLeftOut := by
        rw [List.mem_filter]
        refine ⟨mem_outDarts.mpr ⟨pD_lt hL.lt hxlt, ?_, ?_⟩, by rw [hxS]; exact hxl⟩
        · rw [presentFwd_pD hL hxlt hxpr]; exact hxpf
        · rw [vt_pD hL hxlt, hxvt]
      rw [hdSf] at this
      simp only [List.mem_singleton] at this
      exact bd_pD_inj hV' hxlt hd1lt (by rw [this, hdS1])
  rw [hfil]
  simp only
  congr 1
  omega

/-- **N1, left.**  The half-plane leftmost out-edge at `endId (shiftSeq ξ m) i σ` is the plane one, with no
definedness hypothesis. -/
theorem leftOut_half_plane_nodef {ξ : ℤ → Step} (_hO : OscZ ξ) (hV : VertexExh ξ) {m : ℤ} {i : ℕ}
    {σ : Bool} {t : ℤ} (hp : leftOutPlane ξ (m + (i : ℤ)) σ = some t) (hmt : m ≤ t) :
    leftOutHalf (shiftSeq ξ m) (endId (shiftSeq ξ m) i σ) = some (lamId (shiftSeq ξ m) (t - m).toNat) := by
  obtain ⟨K0, hK⟩ := bd_leftOut_stage hV hp hmt
  unfold leftOutHalf
  apply BipolarBusemann.Internal.Quadrant.evLim_eq_some
  rw [Filter.eventually_atTop]
  exact ⟨K0, hK⟩

end BipolarBusemann.Internal.Section4

end
