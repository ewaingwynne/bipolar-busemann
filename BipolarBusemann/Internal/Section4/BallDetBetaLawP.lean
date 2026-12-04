module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetBetaLaw
public import BipolarBusemann.Internal.Section4.RigidHdetStructShared

/-!
# `BallDet`, G3: the rotation law at the darts of the geodesic (packet BALLDET-F, round 3)

Setting of `BallDetBetaLaw`.

* `hat_of_LR_prime`: an edge of the lower-right boundary of a stage that borders a face of `M̂'` is the image of an
  edge of `M(ẑ)` (it is the old active edge, or it is created by an east step with empty upper-right list of the
  shifted walk, an `S_1` edge).
* `beta_law_inA_fwdP`: `LinA` at a forward dart of `ι ∘ q` that is not shared.
* `beta_law_inA_revP`: `LinA` at a reverse dart of `ι ∘ q`: the sector on the right of the geodesic contains no
  dart of `C` (backwards along the rotation from the first dart of `C`: its right face is recorded and is a left face
  of `ι ∘ q`, so the previous dart is again a dart of `C ∪ A`; at the reverse dart of the geodesic the right face of
  an edge of the geodesic would be a left face, contradicting J1).
* `beta_law_inA_all`: **`LinA`** for every dart of `A` at a frozen vertex.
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
/-- an edge of the lower-right boundary bordering a face of `M̂'` is the image of an edge of `M(ẑ)` -/
theorem hat_of_LR_prime (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n]) {K a : ℕ}
    (ha : a ∈ (stageN (shiftSeq ξ 0) K).LR) (hP : a ∈ PrimeEdges ξ n) :
    ∃ i, a = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) := by
  obtain ⟨f, hPf, s, hs⟩ := hP
  have hnone := LR_right_none ha
  cases s with
  | true => rw [hnone] at hs; exact absurd hs (by simp)
  | false =>
    obtain ⟨t1, x1, y1, hz1, hf1, hmem1⟩ := faceSide_origin _ hs
    simp only [Bool.false_eq_true, ite_false] at hmem1
    have hnt1 : n ≤ t1 := by
      by_contra hcon
      exact prime_not_old hPf ⟨t1, not_le.1 hcon, x1, y1, hz1, hf1⟩
    by_cases hold : a < (stageN (shiftSeq ξ 0) n).E.length
    · have hUL : a ∈ (stageN (shiftSeq ξ 0) t1).UL := by
        have hmono := stageN_E_mono (shiftSeq ξ 0) hnt1
        simp only [newFace, List.mem_append, List.mem_map, List.mem_range] at hmem1
        rcases hmem1 with ⟨b, -, hb⟩ | h'
        · omega
        · exact List.mem_of_mem_drop h'
      rcases (old_ul_or_ur (shiftSeq ξ 0) n hold t1 hnt1).1 hUL with h | h
      · rw [hW] at h
        refine ⟨0, ?_⟩
        rw [hatEdgeId_zero]
        simpa using h
      · obtain ⟨i, hi⟩ := stub_hat hc h hUL hnt1
        exact ⟨i, hi.symm⟩
    · rcases LR_created K a ha with h0 | ⟨t, -, hz, hUR, hat, hlam⟩
      · have := (good_stageN (shiftSeq ξ 0) n).E_pos
        omega
      · have htn : n ≤ t := by
          by_contra hcon
          have h1 := stageN_E_mono (shiftSeq ξ 0) (show t + 1 ≤ n by omega)
          have h2 := KState.lamId_lt (shiftSeq ξ 0) (t + 1)
          omega
        obtain ⟨j, rfl⟩ : ∃ j, t = n + j := ⟨t - n, by omega⟩
        obtain ⟨π, ψ, k, r, hE, -, -, -, -⟩ := glue_iface (shiftSeq ξ 0) n j
        have hsUR : (stageN (shiftN n (shiftSeq ξ 0)) j).UR = [] := by
          obtain ⟨Q, hQ⟩ := hE.emb.ur
          rw [hUR] at hQ
          cases hs' : (stageN (shiftN n (shiftSeq ξ 0)) j).UR with
          | nil => rfl
          | cons w s' => rw [hs'] at hQ; simp at hQ
        have hzs : shiftSeq ξ (n : ℤ) = shiftN n (shiftSeq ξ 0) := shiftSeq_natCast ξ n
        have hzj : (shiftSeq ξ (n : ℤ)) j = Step.east := by
          rw [hzs]; simpa [shiftN] using hz
        have hs1 := east_b_S1c hc.hL hc.hR hzj (by rw [hzs]; exact hsUR)
        obtain ⟨i, hi⟩ := canon_surj hc.hL hc.hR ⟨j + 1, rfl⟩ hs1
        have hij : jdict (shiftSeq ξ (n : ℤ)) i = j + 1 := KState.lamId_inj _ hi
        refine ⟨i, ?_⟩
        rw [hatEdgeId_lam, hij, ← hlam]
        congr 1

include hc hg hq in
/-- **`LinA` at a forward dart of the geodesic that is not shared.** -/
theorem beta_law_inA_fwdP
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    {K k0 d : ℕ} (hK : k0 ≤ K) (hdS : d < 2 * (stageN (shiftSeq ξ 0) K).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) K).vt d))
    (hnsh : ¬ (d / 2 ∈ PrimeEdges ξ n ∧ d % 2 = 0)) (hdP : d / 2 ∈ hatEdgeId ξ n '' Set.range q)
    (hev : d % 2 = 0) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) K)
      (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y) :
    StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n ∪
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y := by
  have hS := good_stageN (shiftSeq ξ 0) K
  have hfzK := p41_fz_stageN (shiftSeq ξ 0) hK hfz
  let D : Fin (2 * (stageN (shiftSeq ξ 0) K).E.length) := ⟨d, hdS⟩
  have ho : d ∉ (stageN (shiftSeq ξ 0) K).outerCycle := by
    intro hout
    rcases mem_outerCycle_iff.1 hout with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exact hfzK.2 (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩)
    · exact hfzK.2 (Or.inr (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩))
    · omega
    · omega
  obtain ⟨F, hF1, hF2⟩ := rot_face D ho
  have hdec : decide (d % 2 = 1) = false := by simp [hev]
  rw [show D.1 = d from rfl, hdec] at hF1
  have hFL : F ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) :=
    ⟨d / 2, hdP, F, hF1, ReflTransGen.refl⟩
  have hrotA : ((kmapCM (stageN (shiftSeq ξ 0) K) hS).rot D).1 / 2 ∈
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true := by
    rcases leftFaces_prime_or_hat hc hg hq hW hJ hFL with hP | ⟨fh, hfh, rfl⟩
    · exact absurd ⟨⟨F, hP, false, hF1⟩, hev⟩ hnsh
    · obtain ⟨e0, s0, hs0⟩ := leftFaces_side hfh
      obtain ⟨eh', -, hrot, hes⟩ := bdLeak_face_image hc hg hs0 hF2
      refine ⟨eh', mem_sideEdgesHalf_true.2 (Or.inr ⟨fh, hfh, ?_⟩), hrot.symm⟩
      cases hb : decide ((((kmapCM (stageN (shiftSeq ξ 0) K) (good_stageN (shiftSeq ξ 0) K)).rot D).1 ^^^ 1) % 2 = 1) with
      | false => rw [hb] at hes; exact Or.inl hes
      | true => rw [hb] at hes; exact Or.inr hes
  have hyr : y = ((kmapCM (stageN (shiftSeq ξ 0) K) hS).rot D).1 := hy.unique (stageNext_rot hS D hrotA)
  rw [hyr]
  exact stageNext_rot hS D (Or.inr hrotA)

include hc hg hq in
/-- **`LinA` at a reverse dart of the geodesic.** -/
theorem beta_law_inA_revP
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    {K k0 d : ℕ} (hK : k0 ≤ K) (hdS : d < 2 * (stageN (shiftSeq ξ 0) K).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) K).vt d))
    (hdP : d / 2 ∈ hatEdgeId ξ n '' Set.range q) (hodd : d % 2 = 1) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) K)
      (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y) :
    StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n ∪
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y := by
  classical
  have hS := good_stageN (shiftSeq ξ 0) K
  have hfzK := p41_fz_stageN (shiftSeq ξ 0) hK hfz
  let D : Fin (2 * (stageN (shiftSeq ξ 0) K).E.length) := ⟨d, hdS⟩
  set σ := (kmapCM (stageN (shiftSeq ξ 0) K) hS).rot with hσ
  set A := hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true with hAdef
  obtain ⟨Y, rfl, m, hm, rfl, hYA, hmin⟩ := (stageNext_iff_fret hS A D y).1 hy
  have hPA : hatEdgeId ξ n '' Set.range q ⊆ A := by
    rintro e ⟨p, hp, rfl⟩
    exact ⟨p, mem_sideEdgesHalf_true.2 (Or.inl hp), rfl⟩
  have hvu : ∀ c, (stageN (shiftSeq ξ 0) K).vt ((σ ^ c) D).1 = (stageN (shiftSeq ξ 0) K).vt d := fun c =>
    (Good.vt_sameCycle hS (x := D) (y := (σ ^ c) D) ⟨(c : ℤ), by rw [zpow_natCast]⟩).symm
  have hactP : IsActiveEdge (shiftSeq ξ 0) (d / 2) := by
    obtain ⟨p, ⟨i, rfl⟩, hpe⟩ := hdP
    obtain ⟨i', hi'⟩ := (hq.2.1 i).1
    rw [← hpe, ← hi', hatEdgeId_lam]; exact ⟨_, rfl⟩
  have hpresP := frozen_active_present (shiftSeq ξ 0) hK hfz hdS rfl hactP
  -- no dart of `C` strictly between
  have main : ∀ c, 0 < c → c < m → ((σ ^ c) D).1 / 2 ∈ PrimeEdges ξ n → False := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hc0 hcm huC
      set u := (σ ^ c) D with hu
      have hul := u.2
      have huA : u.1 / 2 ∉ A := hmin c hc0 hcm
      have hnP : u.1 / 2 ∉ hatEdgeId ξ n '' Set.range q := fun h => huA (hPA h)
      have hu' : u.1 ^^^ 1 ∉ (stageN (shiftSeq ξ 0) K).outerCycle := by
        intro hout
        rcases mem_outerCycle_iff.1 hout with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
        · have hua : u.1 = 2 * a + 1 := by
            have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_even] at this; exact this
          have h2 := hvu c
          rw [← hu, hua, vt_bwd] at h2
          exact hfzK.2 (Or.inl ⟨a, ha, Or.inr h2⟩)
        · have hua : u.1 = 2 * a + 1 := by
            have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_even] at this; exact this
          have h2 := hvu c
          rw [← hu, hua, vt_bwd] at h2
          exact hfzK.2 (Or.inr (Or.inl ⟨a, ha, Or.inr h2⟩))
        · have hua : u.1 = 2 * a := by
            have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_odd] at this; exact this
          have haC : a ∈ PrimeEdges ξ n := by
            have : u.1 / 2 = a := by omega
            rw [← this]; exact huC
          obtain ⟨i, hi⟩ := hat_of_LR_prime hc hW ha haC
          apply huA
          have : u.1 / 2 = a := by omega
          rw [this, hi]
          exact ⟨_, prime_hat_edge_mem hc hg hq (hi ▸ haC), rfl⟩
        · have hua : u.1 = 2 * a := by
            have := congrArg (· ^^^ 1) h; simp only [xor1_xor1, xor1_odd] at this; exact this
          have h2 := hvu c
          rw [← hu, hua, vt_fwd] at h2
          have hss := (hS.inv.src_ll a ha).1
          have hd2 : d = 2 * (d / 2) + 1 := by omega
          have hnot := hS.inv.src_pres (d / 2) (by omega) hpresP
          apply hnot
          rw [← vt_bwd, ← hd2, ← h2]
          exact hss
      obtain ⟨G, hG⟩ := faceId_of_not_outer (xor1_lt hul) hu'
      have hGs := sliceFaceSide_of_stage_dart hG
      rw [xor1_div] at hGs
      have hGL : G ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
        have hmem : u.1 / 2 ∈ SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true := by
          rw [hside]; exact Or.inl huC
        rcases mem_sideEdgesHalf_true.1 hmem with h1 | ⟨f, hf, hfs⟩
        · exact absurd h1 hnP
        · exact leftFaces_of_edge hnP hf hfs hGs
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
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
      rcases Nat.eq_zero_or_pos c' with h0 | hpos
      · -- the previous dart is the reverse dart of the geodesic
        have hwD : w = D := by rw [hw, h0]; simp
        rw [hwD] at hws
        have e3 : decide (D.1 % 2 = 1) = true := by simp [show D.1 = d from rfl, hodd]
        rw [e3] at hws
        exact hJ G ⟨d / 2, hdP, G, hws, ReflTransGen.refl⟩ hGL
      · have hwmem : w.1 / 2 ∈ SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true := by
          refine mem_sideEdgesHalf_true.2 (Or.inr ⟨G, hGL, ?_⟩)
          cases hb : decide (w.1 % 2 = 1) with
          | false => rw [hb] at hws; exact Or.inl hws
          | true => rw [hb] at hws; exact Or.inr hws
        rw [hside] at hwmem
        rcases hwmem with h | h
        · exact ih c' (by omega) hpos (by omega) h
        · exact hmin c' hpos (by omega) h
  refine (stageNext_iff_fret hS _ D ((σ ^ m) D).1).2 ⟨(σ ^ m) D, rfl, m, hm, rfl, Or.inr hYA, ?_⟩
  intro c hc0 hcm h
  rcases h with h | h
  · exact main c hc0 hcm h
  · exact hmin c hc0 hcm h

include hc hg hq in
/-- **`LinA`** for every dart of `A` at a frozen vertex. -/
theorem beta_law_inA_all
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    {K k0 d : ℕ} (hK : k0 ≤ K) (hdS : d < 2 * (stageN (shiftSeq ξ 0) K).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) K).vt d))
    (hdA : d / 2 ∈ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hnsh : ¬ (d / 2 ∈ PrimeEdges ξ n ∧ d % 2 = 0)) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) K)
      (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y) :
    StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n ∪
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y := by
  by_cases hdP : d / 2 ∈ hatEdgeId ξ n '' Set.range q
  · rcases Nat.mod_two_eq_zero_or_one d with hev | hodd
    · exact beta_law_inA_fwdP hc hg hq hW hJ hK hdS hfz hnsh hdP hev hy
    · exact beta_law_inA_revP hc hg hq hW hJ hside hK hdS hfz hdP hodd hy
  · exact beta_law_inA hc hg hq hW hJ hside hK hdS hfz hdA hnsh hdP hy

end BipolarBusemann.Internal.Section4

end
