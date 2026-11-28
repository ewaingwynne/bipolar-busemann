module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRegionFinArc
public import BipolarBusemann.Internal.Section4.Lemma43West

/-!
# Slice structure (packet SS), finiteness, part 2: the lower boundary between `x_k` and `x_{k-1}`

`slice_bottom_arc`: there is a stage `K0` such that in every later stage the outer cycle contains an arc `B`
which is a walk from `x_k` to `x_{k-1}`, consists of darts of edges of the stage `K0`, and whose darts start at
`x_k` or at vertices without outgoing edge.  For `k ≥ 1` it is the reverse dart of the boundary edge
`λ_{η_{k-1}}` (`sliceBdy_edge`); for `k ≤ 0` it is the stretch of the lower-left boundary between the two
western vertices (`west_bottom_arc`: the reversed list `LL` is stable, `lemma_2_7_mono_LL`, and the vertices
strictly between two consecutive `x`'s have no outgoing edge by the definition of `xWest`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter

theorem list_split3 (S : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    S = S.take a ++ (S.drop a).take (b - a) ++ S.drop b := by
  have h1 : (S.drop a).drop (b - a) = S.drop b := by
    rw [List.drop_drop]; congr 1; omega
  rw [List.append_assoc, ← h1, List.take_append_drop, List.take_append_drop]

/-- The tail of the `j`-th edge of the lower-left boundary (from the east) is the western vertex `j + 1`. -/
theorem westVtx_succ_stage {ζ : ℕ → Step} {K0 K j : ℕ} (hK : K0 ≤ K)
    (hj : j < (stageN ζ K0).LL.reverse.length) :
    westVtx ζ (j + 1) = some ((stageN ζ K).edge ((stageN ζ K0).LL.reverse[j])).tail := by
  have hll := llEntry_eq ζ (m := K0) (i := j) (by simpa [LLn] using hj)
  have hmem : (stageN ζ K0).LL.reverse[j] ∈ (stageN ζ K0).LL := by
    have := List.getElem_mem hj; exact List.mem_reverse.mp this
  have hlt : (stageN ζ K0).LL.reverse[j] < (stageN ζ K).E.length :=
    lt_of_lt_of_le ((good_stageN ζ K0).inv.wf.lt _ (by simp)) (stageN_E_mono ζ hK)
  simp only [westVtx]
  rw [hll, Option.bind_some, edgeEnd_tail_eq ζ hlt]

theorem walk_vt_zero {s : KState} {a b : ℕ} {l : List ℕ} (h : Walk s a l b) (hl : 0 < l.length) :
    s.vt l[0] = a := by
  cases h with
  | nil => simp at hl
  | cons hv _ => simpa using hv

theorem westVtx_succ_stage' {ζ : ℕ → Step} {K0 K j e : ℕ} (hK : K0 ≤ K)
    (h : (stageN ζ K0).LL.reverse[j]? = some e) :
    westVtx ζ (j + 1) = some ((stageN ζ K).edge e).tail ∧ e < (stageN ζ K0).E.length := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨westVtx_succ_stage hK hj, (good_stageN ζ K0).inv.wf.lt _ ?_⟩
  have := List.getElem_mem hj
  simp

theorem list_split3' (S : List ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ S.length) :
    ∃ S1 Bm S3 : List ℕ, S = S1 ++ Bm ++ S3 ∧ S1.length = a ∧ Bm.length = b - a :=
  ⟨S.take a, (S.drop a).take (b - a), S.drop b, list_split3 S hab, by simp; omega, by simp; omega⟩

/-- **The lower-left boundary between two western vertices, as an arc of the outer cycle of a late stage.** -/
theorem west_bottom_arc {ζ : ℕ → Step} {t' t₁ K0 K : ℕ} (htt : t' ≤ t₁)
    (hlen : t₁ < (stageN ζ K0).LL.reverse.length) {x' : ℕ} (hx' : westVtx ζ t' = some x') (hK : K0 ≤ K) :
    ∃ (Pre B Post : List ℕ) (c2 : ℕ), (stageN ζ K).outerCycle = Pre ++ B ++ Post ∧
      Walk (stageN ζ K) x' B c2 ∧ B ≠ [] ∧ westVtx ζ (t₁ + 1) = some c2 ∧
      (∀ d ∈ B, d / 2 < (stageN ζ K0).E.length) ∧
      ∀ d ∈ B, (stageN ζ K).vt d = x' ∨
        ∃ j, t' < j ∧ j ≤ t₁ ∧ westVtx ζ j = some ((stageN ζ K).vt d) := by
  have hs := good_stageN ζ K
  obtain ⟨T, hT⟩ := lemma_2_7_mono_LL ζ hK
  have hrev : (stageN ζ K).LL.reverse = (stageN ζ K0).LL.reverse ++ T.reverse := by
    rw [← hT, List.reverse_append]
  obtain ⟨S1, Bm, S3, hSeq, hS1, hBm⟩ :=
    list_split3' (stageN ζ K0).LL.reverse (a := t') (b := t₁ + 1) (by omega) (by omega)
  have hidx : ∀ i (hi : i < Bm.length), (stageN ζ K0).LL.reverse[t' + i]? = some Bm[i] := by
    intro i hi
    rw [hSeq, List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega)]
    rw [List.getElem?_eq_getElem (by omega)]
    congr 2; omega
  obtain ⟨c, hc⟩ := hs.closed _ (outerCycle_mem_cycles _)
  have hO : (stageN ζ K).outerCycle =
      (((stageN ζ K).UL.map (2 * ·) ++ (stageN ζ K).UR.map (2 * ·) ++
        (stageN ζ K).LR.reverse.map (2 * · + 1)) ++ S1.map (2 * · + 1)) ++ Bm.map (2 * · + 1) ++
        (S3.map (2 * · + 1) ++ T.reverse.map (2 * · + 1)) := by
    unfold KState.outerCycle
    rw [hrev, hSeq]
    simp only [List.map_append, List.append_assoc]
  rw [hO] at hc
  obtain ⟨cB, h12, -⟩ := Walk.append_iff.mp hc
  obtain ⟨c1, hpre, hB⟩ := Walk.append_iff.mp h12
  -- the start of the arc
  have hc1 : c1 = x' := by
    rcases Nat.eq_zero_or_pos t' with h0 | hpos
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
      rw [h0] at hx'
      simp only [westVtx] at hx'
      have h1 := endId_eq_edge_ends ζ (Nat.zero_le K) false
      have hl0 : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
      simp only [Bool.false_eq_true, ite_false, hl0] at h1
      rw [← hen, ← h1]; exact Option.some.inj hx'
    · have hne : S1 ≠ [] := by intro hh; rw [hh] at hS1; simp at hS1; omega
      obtain ⟨S1', e1, hS1'⟩ : ∃ S1' e1, S1 = S1' ++ [e1] :=
        ⟨S1.dropLast, S1.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      have hlen1 : S1'.length = t' - 1 := by rw [hS1'] at hS1; simp at hS1; omega
      have hget : (stageN ζ K0).LL.reverse[t' - 1]? = some e1 := by
        rw [hSeq, hS1', List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by omega)]
        simp [hlen1]
      rw [hS1'] at hpre
      simp only [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc] at hpre
      obtain ⟨u, -, hlast⟩ := Walk.append_iff.mp hpre
      obtain ⟨-, hnil⟩ := Walk.cons_iff.mp hlast
      have hen := Walk.nil_iff.mp hnil
      rw [en_bwd] at hen
      have hw := (westVtx_succ_stage' hK hget).1
      rw [show t' - 1 + 1 = t' by omega, hx'] at hw
      rw [← hen]; exact (Option.some.inj hw).symm
  subst hc1
  -- the end of the arc
  have hneB : Bm ≠ [] := by intro hh; rw [hh] at hBm; simp at hBm; omega
  obtain ⟨Bm', eL, hBm'⟩ : ∃ Bm' eL, Bm = Bm' ++ [eL] :=
    ⟨Bm.dropLast, Bm.getLast hneB, (List.dropLast_append_getLast hneB).symm⟩
  have hlenB : Bm'.length = t₁ - t' := by rw [hBm'] at hBm; simp at hBm; omega
  have hgetL : (stageN ζ K0).LL.reverse[t₁]? = some eL := by
    have := hidx (t₁ - t') (by omega)
    rw [show t' + (t₁ - t') = t₁ by omega] at this
    rw [this]; congr 1
    simp [hBm', hlenB]
  have hcB : cB = ((stageN ζ K).edge eL).tail := by
    have hB' := hB
    rw [hBm'] at hB'
    simp only [List.map_append, List.map_cons, List.map_nil] at hB'
    obtain ⟨u, -, hlast⟩ := Walk.append_iff.mp hB'
    obtain ⟨-, hnil⟩ := Walk.cons_iff.mp hlast
    have hen := Walk.nil_iff.mp hnil
    rw [en_bwd] at hen
    exact hen.symm
  refine ⟨_, Bm.map (2 * · + 1), _, cB, hO, hB, by simpa using hneB, ?_, ?_, ?_⟩
  · rw [hcB]; exact (westVtx_succ_stage' hK hgetL).1
  · intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    rw [show (2 * Bm[i] + 1) / 2 = Bm[i] by omega]
    exact (westVtx_succ_stage' hK (hidx i hi)).2
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · left
      exact walk_vt_zero hB hi
    · right
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hstep := hB.step i' hi
      have hi' : i' < Bm.length := by simp at hi; omega
      have hel : (Bm.map (2 * · + 1))[i'] = 2 * Bm[i'] + 1 := by simp
      rw [hstep, hel, en_bwd]
      refine ⟨t' + i' + 1, by omega, by simp at hi; omega, ?_⟩
      exact (westVtx_succ_stage' hK (hidx i' hi')).1

open Classical in
theorem xWest_spec {ζ : ℕ → Step} {i x : ℕ} (h : xWest ζ i = some x) :
    ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = i ∧ westVtx ζ t = some x := by
  unfold xWest at h
  by_cases hex : ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = i
  · rw [dite_eq_left hex] at h
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, h⟩
  · rw [dite_eq_right hex] at h
    exact absurd h (by simp)

/-- **The lower boundary between `x_k` and `x_{k-1}` as an arc of the outer cycle of all late stages.**  The arc
is a walk from `x_k` to `x_{k-1}`, its darts are darts of edges of a fixed stage `K0`, and they start at `x_k` or
at vertices without outgoing edge. -/
theorem slice_bottom_arc {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ} {x x' : ℕ}
    (hx : xk ζ (k - 1) = some x) (hx' : xk ζ k = some x') :
    ∃ K0, ∀ K, K0 ≤ K → ∃ Pre B Post : List ℕ, (stageN ζ K).outerCycle = Pre ++ B ++ Post ∧
      Walk (stageN ζ K) x' B x ∧ B ≠ [] ∧ (∀ d ∈ B, d / 2 < (stageN ζ K0).E.length) ∧
      ∀ d ∈ B, (stageN ζ K).vt d = x' ∨ ¬ HasOut ζ ((stageN ζ K).vt d) := by
  classical
  rcases lt_or_ge 0 k with hk | hk
  · -- the east case: one boundary edge
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [show (j : ℤ) + 1 - 1 = (j : ℤ) by omega] at hx
    obtain ⟨-, ht, hh, -⟩ := sliceBdy_edge hR j
    rw [hx] at ht
    rw [hx'] at hh
    refine ⟨eta ζ j, fun K hK => ?_⟩
    have hlt : j < (stageN ζ K).LR.length := by
      have h1 := LRn_eta hR j
      have h3 := LRn_mono ζ hK
      simp only [LRn] at h1 h3; omega
    have hent := lrEntry_eq ζ hlt
    rw [lrEntry_eta hR j] at hent
    have hmem : lamId ζ (eta ζ j) ∈ (stageN ζ K).LR := by
      rw [Option.some.inj hent]; exact List.getElem_mem hlt
    have helt : lamId ζ (eta ζ j) < (stageN ζ K).E.length :=
      lt_of_lt_of_le (lamId_lt ζ _) (stageN_E_mono ζ hK)
    have htail := Option.some.inj ((edgeEnd_tail_eq ζ helt).symm.trans ht)
    have hhead := Option.some.inj ((edgeEnd_head_eq ζ helt).symm.trans hh)
    have hO : 2 * lamId ζ (eta ζ j) + 1 ∈ (stageN ζ K).outerCycle :=
      mem_outerCycle_iff.mpr (Or.inr (Or.inr (Or.inl ⟨_, hmem, rfl⟩)))
    obtain ⟨Pre, Post, hsplit⟩ := List.append_of_mem hO
    refine ⟨Pre, [2 * lamId ζ (eta ζ j) + 1], Post, by rw [hsplit]; simp, ?_, by simp, ?_, ?_⟩
    · refine Walk.cons (by rw [vt_bwd, hhead]) ?_
      rw [en_bwd, htail]; exact Walk.nil _
    · intro d hd
      rw [List.mem_singleton.mp hd, show (2 * lamId ζ (eta ζ j) + 1) / 2 = lamId ζ (eta ζ j) by omega]
      exact lamId_lt ζ _
    · intro d hd
      rw [List.mem_singleton.mp hd, vt_bwd, hhead]
      exact Or.inl rfl
  · -- the west case
    unfold xk at hx hx'
    rw [ite_eq_right (by omega)] at hx hx'
    rw [show (-(k - 1)).toNat = (-k).toNat + 1 by omega] at hx
    obtain ⟨t', hW', hc', hv'⟩ := xWest_spec hx'
    obtain ⟨t, hW, hc, hv⟩ := xWest_spec hx
    have htt : t' < t := by
      by_contra hh
      have := Nat.count_monotone (WestOut ζ) (show t ≤ t' by omega)
      omega
    obtain ⟨t₁, rfl⟩ : ∃ t₁, t = t₁ + 1 := ⟨t - 1, by omega⟩
    have hll : ∃ e, llEntry ζ t₁ = some e := by
      simp only [westVtx] at hv
      obtain ⟨e, he, -⟩ := Option.bind_eq_some_iff.mp hv
      exact ⟨e, he⟩
    obtain ⟨e, he⟩ := hll
    unfold llEntry at he
    obtain ⟨K0, hK0⟩ := (evLim_some_ev he).exists
    have hlen : t₁ < (stageN ζ K0).LL.reverse.length := (List.getElem?_eq_some_iff.mp hK0).1
    refine ⟨K0, fun K hK => ?_⟩
    obtain ⟨Pre, B, Post, c2, hO, hw, hne, hc2, hold, hvt⟩ :=
      west_bottom_arc (t' := t') (t₁ := t₁) (by omega) hlen hv' hK
    have hcx : c2 = x := Option.some.inj (hc2.symm.trans hv)
    subst hcx
    refine ⟨Pre, B, Post, hO, hw, hne, hold, fun d hd => ?_⟩
    rcases hvt d hd with h1 | ⟨j, hj1, hj2, hj3⟩
    · exact Or.inl h1
    · right
      intro hout
      have hWj : WestOut ζ j := ⟨_, hj3, hout⟩
      have h1 : Nat.count (WestOut ζ) (t' + 1) = Nat.count (WestOut ζ) t' + 1 := by
        rw [Nat.count_succ, ite_eq_left hW']
      have h2 : Nat.count (WestOut ζ) (j + 1) = Nat.count (WestOut ζ) j + 1 := by
        rw [Nat.count_succ, ite_eq_left hWj]
      have h3 := Nat.count_monotone (WestOut ζ) (show t' + 1 ≤ j by omega)
      have h4 := Nat.count_monotone (WestOut ζ) (show j + 1 ≤ t₁ + 1 by omega)
      omega

end BipolarBusemann.Internal.Section4

end
