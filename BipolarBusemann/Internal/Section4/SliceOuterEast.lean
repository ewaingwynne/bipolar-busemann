module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceOuterLeft
public import BipolarBusemann.Internal.Section4.Prop41LawFreezeAE

/-!
# Slice structure (packet SS), round 3: the outer corner at an eastern boundary vertex

* `ll_dart_vt`: the reverse dart of the `p`-th lower-left edge (from the east) starts at the western vertex `p`.
* `westVtx_ne_east`: a western boundary vertex is not an eastern vertex `x_{j+1}`.
* `east_outer_unique`: in all late stages, the only dart of the outer cycle starting at `x_{j+1}` is the reverse
  dart of the boundary edge `λ_{η_j}` (the vertex is frozen, so it is not an end of an upper boundary edge; the
  heads of the lower-right boundary edges are pairwise distinct).
* `theta_snd_pos_west`: for `k ≤ 0` the second coalescence number is positive (no edge enters `x_k`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- The reverse dart of the `p`-th lower-left edge starts at the western vertex `p`. -/
theorem ll_dart_vt {ζ : ℕ → Step} {K p : ℕ} (hp : p < (stageN ζ K).LL.reverse.length) :
    westVtx ζ p = some ((stageN ζ K).vt (2 * (stageN ζ K).LL.reverse[p] + 1)) := by
  have hs := good_stageN ζ K
  obtain ⟨S1, Bm, S3, hSeq, hS1, hBm⟩ :=
    list_split3' (stageN ζ K).LL.reverse (a := p) (b := p + 1) (by omega) (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, Bm = [e] := List.length_eq_one_iff.mp (by omega)
  have he : (stageN ζ K).LL.reverse[p] = e := by
    have h1 : (stageN ζ K).LL.reverse[p]? = some e := by
      rw [hSeq, List.append_assoc, List.getElem?_append_right (by omega)]
      simp [hS1]
    rw [List.getElem?_eq_getElem hp] at h1
    exact Option.some.inj h1
  obtain ⟨c, hc⟩ := hs.closed _ (outerCycle_mem_cycles _)
  have hO : (stageN ζ K).outerCycle =
      (((stageN ζ K).UL.map (2 * ·) ++ (stageN ζ K).UR.map (2 * ·) ++
        (stageN ζ K).LR.reverse.map (2 * · + 1)) ++ S1.map (2 * · + 1)) ++
        ((2 * e + 1) :: S3.map (2 * · + 1)) := by
    unfold KState.outerCycle
    rw [hSeq]
    simp only [List.map_append, List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
  rw [hO] at hc
  obtain ⟨c1, hpre, hrest⟩ := Walk.append_iff.mp hc
  rw [he, hrest.vt_head]
  rcases Nat.eq_zero_or_pos p with h0 | hpos
  · have hS1nil : S1 = [] := List.length_eq_zero_iff.mp (hS1.trans h0)
    rw [hS1nil, List.map_nil, List.append_nil] at hpre
    obtain ⟨r, hr⟩ := lemma_2_7_mono_LR ζ (Nat.zero_le K)
    have h0LR : (stageN ζ 0).LR = [0] := by simp [stageN, KState.init]
    rw [h0LR] at hr
    rw [← hr] at hpre
    simp only [List.singleton_append, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      ← List.append_assoc] at hpre
    obtain ⟨u, -, hlast⟩ := Walk.append_iff.mp hpre
    obtain ⟨-, hnil⟩ := Walk.cons_iff.mp hlast
    have hen := Walk.nil_iff.mp hnil
    rw [en_bwd] at hen
    have h1 := endId_eq_edge_ends ζ (Nat.zero_le K) false
    have hl0 : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
    simp only [Bool.false_eq_true, ite_false, hl0] at h1
    rw [h0, ← hen, ← h1]
    simp [westVtx]
  · have hne : S1 ≠ [] := by intro hh; rw [hh] at hS1; simp at hS1; omega
    obtain ⟨S1', e1, hS1'⟩ : ∃ S1' e1, S1 = S1' ++ [e1] :=
      ⟨S1.dropLast, S1.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hlen1 : S1'.length = p - 1 := by rw [hS1'] at hS1; simp at hS1; omega
    have hget : (stageN ζ K).LL.reverse[p - 1]? = some e1 := by
      rw [hSeq, hS1', List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by omega)]
      simp [hlen1]
    rw [hS1'] at hpre
    simp only [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc] at hpre
    obtain ⟨u, -, hlast⟩ := Walk.append_iff.mp hpre
    obtain ⟨-, hnil⟩ := Walk.cons_iff.mp hlast
    have hen := Walk.nil_iff.mp hnil
    rw [en_bwd] at hen
    have hw := (westVtx_succ_stage' (le_refl K) hget).1
    rw [show p - 1 + 1 = p by omega] at hw
    rw [← hen]; exact hw

theorem eta_lt_of_lt {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {a b : ℕ} (h : a < b) :
    eta ζ a < eta ζ b := by
  by_contra hh
  have h1 := LRn_mono ζ (show eta ζ b ≤ eta ζ a by omega)
  rw [LRn_eta hR, LRn_eta hR] at h1
  omega

/-- The head of the boundary edge `λ_{η_j}` in the stage `η_j`: it is `x_{j+1}`, a vertex of that stage; for
`j ≥ 1` it is the vertex created by the east step `η_j - 1`. -/
theorem east_vertex_id {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (j : ℕ) {x' : ℕ}
    (hx' : xk ζ ((j : ℤ) + 1) = some x') :
    x' < (stageN ζ (eta ζ j)).nv ∧
      (0 < j → ∃ n, eta ζ j = n + 1 ∧ ζ n = Step.east ∧ x' = (stageN ζ n).nv) := by
  obtain ⟨-, -, hh, -⟩ := sliceBdy_edge hR j
  rw [hx'] at hh
  have hhead := Option.some.inj ((edgeEnd_head_eq ζ (lamId_lt ζ (eta ζ j))).symm.trans hh)
  refine ⟨?_, fun hj => ?_⟩
  · rw [← hhead]
    exact ((good_stageN ζ (eta ζ j)).inv.wf.edge_lt (lamId_lt ζ (eta ζ j))).2
  · obtain ⟨n, hn, -, -, hnv⟩ := eta_new hR hj
    obtain ⟨-, h0 | ⟨n', hn', hz⟩⟩ := sliceBdy_cr hR j
    · omega
    · have : n' = n := by omega
      subst this
      refine ⟨n', hn, hz, ?_⟩
      rw [← hhead, ← hnv]
      simp only [hn]

/-- A western boundary vertex is not an eastern vertex `x_{j+1}`. -/
theorem westVtx_ne_east {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (j : ℕ) {x' p : ℕ}
    (hx' : xk ζ ((j : ℤ) + 1) = some x') (hw : westVtx ζ p = some x') : False := by
  obtain ⟨hlt, hid⟩ := east_vertex_id hR j hx'
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [westVtx] at hw
    have h1 := t17_xk_nat hR (j + 1)
    rw [Nat.cast_add, Nat.cast_one, hx'] at h1
    exact endId_ne_eta hR (show 0 < j + 1 by omega) (eta_pos hR (by omega))
      ((Option.some.inj hw).trans (Option.some.inj h1))
  · -- the vertex `westVtx p` is created by a face step
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have hw' := hw
    simp only [westVtx] at hw'
    obtain ⟨e, he, -⟩ := Option.bind_eq_some_iff.mp hw'
    unfold llEntry at he
    obtain ⟨K, hK⟩ := (evLim_some_ev he).exists
    have hlen : p' < (stageN ζ K).LL.reverse.length := (List.getElem?_eq_some_iff.mp hK).1
    obtain ⟨n0, x0, y0, -, hz, h3, h4, h5⟩ := westVtx_chunk ζ (t := p' + 1) (by omega) (N := K) (by
      have : p' < LLn ζ K := by simpa [LLn] using hlen
      omega)
    rw [hw] at h5
    have hv := Option.some.inj h5
    have hf := LLn_face hz
    have hnv : (stageN ζ (n0 + 1)).nv = (stageN ζ n0).nv + KState.fm (stageN ζ n0) x0 + y0 := by
      rw [stageN_face hz, KState.stepFace_nv]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [eta_zero] at hlt
      have := nv_stageN_mono ζ (Nat.zero_le n0); omega
    · obtain ⟨n, hn, hzn, hxn⟩ := hid hj
      rcases lt_trichotomy n0 n with h | h | h
      · have := nv_stageN_mono ζ (show n0 + 1 ≤ n by omega); omega
      · subst h; rw [hz] at hzn; exact Step.noConfusion hzn
      · have := nv_stageN_mono ζ (show eta ζ j ≤ n0 by omega); omega

/-- **The outer corner at `x_{j+1}`.**  In all late stages the only dart of the outer cycle starting at
`x_{j+1}` is the reverse dart of the boundary edge `λ_{η_j}`. -/
theorem east_outer_unique {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR' : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (j : ℕ) {x' : ℕ}
    (hx' : xk ζ ((j : ℤ) + 1) = some x') :
    ∀ᶠ K in atTop, ∀ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = x' →
      d = 2 * lamId ζ (eta ζ j) + 1 := by
  obtain ⟨hlt, -⟩ := east_vertex_id hR j hx'
  obtain ⟨kf, hfz⟩ := p41_exists_fz ζ hL hR' hlt
  have hxe : x' = endId ζ (eta ζ (j + 1)) false := by
    have h1 := t17_xk_nat hR (j + 1)
    rw [Nat.cast_add, Nat.cast_one, hx'] at h1
    exact Option.some.inj h1
  filter_upwards [eventually_ge_atTop kf] with K hK d hd hv
  have hfzK := p41_fz_stageN ζ hK hfz
  rcases mem_outerCycle_iff.mp hd with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [vt_fwd] at hv
    exact absurd (Or.inl ⟨a, ha, Or.inl hv⟩) hfzK.2
  · rw [vt_fwd] at hv
    exact absurd (Or.inr (Or.inl ⟨a, ha, Or.inl hv⟩)) hfzK.2
  · rw [vt_bwd] at hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hent := lrEntry_eq ζ hi
    rw [lrEntry_eta hR i] at hent
    have ha' : (stageN ζ K).LR[i] = lamId ζ (eta ζ i) := (Option.some.inj hent).symm
    obtain ⟨-, -, h3⟩ := t17_edge hR i
    have helt : lamId ζ (eta ζ i) < (stageN ζ K).E.length := by
      rw [← ha']; exact (good_stageN ζ K).inv.wf.lt _ (by simp [List.getElem_mem hi])
    have hhead := Option.some.inj ((edgeEnd_head_eq ζ helt).symm.trans h3)
    rw [ha', hhead, hxe] at hv
    have hij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hv (endId_ne_eta hR (show 0 < j + 1 by omega) (eta_lt_of_lt hR (by omega)))
      · exact h
      · exact absurd hv.symm (endId_ne_eta hR (show 0 < i + 1 by omega) (eta_lt_of_lt hR (by omega)))
    rw [ha', hij]
  · exfalso
    have ha' : a ∈ (stageN ζ K).LL.reverse := List.mem_reverse.mpr ha
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha'
    have := ll_dart_vt (ζ := ζ) (K := K) hp
    rw [hv] at this
    exact westVtx_ne_east hR j hx' this

/-- **For `k ≤ 0` the second coalescence number is positive**: no edge of `M_{0,∞}` enters `x_{-i}`. -/
theorem theta_snd_pos_west {X : XDPKind} {ξ : ℤ → Step} (hreg : PlaneReg ξ) (i : ℕ)
    {x x' : ℕ} {p q : ℕ → ℕ} (hx' : xk (shiftSeq ξ 0) (-(i : ℤ)) = some x')
    (hp : IsInfGeodesic X (shiftSeq ξ 0) x p) (hq : IsInfGeodesic X (shiftSeq ξ 0) x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1) : 1 ≤ θ.2 := by
  have hL := hL_of_oscZ hreg.osc
  by_contra h0
  have h2 : θ.2 = 0 := by omega
  rw [xk_neg hL] at hx'
  have ex' : x' = endId (shiftSeq ξ 0) (Tk (shiftSeq ξ 0) i) false := (Option.some.inj hx').symm
  have hpq : p θ.1 = q 0 := by simpa [h2] using hθ 0
  have hhead : edgeEnd (shiftSeq ξ 0) (p (θ.1 - 1)) true = some x' := by
    rw [(hp.2.1 (θ.1 - 1)).2, show θ.1 - 1 + 1 = θ.1 by omega, hpq]; exact hq.1
  obtain ⟨j, hj⟩ := (hp.2.1 (θ.1 - 1)).1
  have hend := edgeEnd_lamId (shiftSeq ξ 0) j true
  rw [hj, hhead] at hend
  have hjx : endId (shiftSeq ξ 0) j true = x' := (Option.some.inj hend).symm
  have hquot := (quot_eq_iff_endId ξ 0 j (Tk (shiftSeq ξ 0) i) true false).mpr (hjx.trans ex')
  have hglue := (BipolarBusemann.MirrorPlaneIso.quot_eq_iff_glue ξ _ _).mp hquot
  have hlt := glue_head_tail_lt hreg hglue
  have hjT : j < Tk (shiftSeq ξ 0) i := by omega
  have hnv : endId (shiftSeq ξ 0) j true < (stageN (shiftSeq ξ 0) j).nv := by
    have := ((good_stageN (shiftSeq ξ 0) j).inv.wf.edge_lt (lamId_lt (shiftSeq ξ 0) j)).2
    simpa [endId, lamId] using this
  rw [hjx, ex'] at hnv
  have := (xk_neg_first hL i j).mp hnv
  omega

end BipolarBusemann.Internal.Section4

end
